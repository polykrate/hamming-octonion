#!/usr/bin/env python3
"""Static subset of Palomar's mechanical requirements, checked locally.

Source of the rules: PalomarRegistry/PalomarPolicy, CONTRIBUTING.md, sections 2-3.
This does NOT replace Palomar's reusable workflow (.github/workflows/palomar-preflight.yml)
or `scripts/verify-comparator.sh`; it catches layout and metadata mistakes before pushing.

Run from the repository root:  python3 scripts/palomar_static_checks.py
Requires PyYAML.
"""

import json
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
problems: list[str] = []
warnings: list[str] = []


def check(cond: bool, message: str) -> None:
    if not cond:
        problems.append(message)


def lean_sources():
    for p in ROOT.rglob("*.lean"):
        rel = p.relative_to(ROOT)
        if ".lake" in rel.parts or ".git" in rel.parts:
            continue
        yield p, rel


# 2. layout
for name in ("lean-toolchain", "lake-manifest.json", "formalization.yaml", "comparator.json"):
    check((ROOT / name).is_file(), f"missing {name}")
lakefiles = [n for n in ("lakefile.toml", "lakefile.lean") if (ROOT / n).is_file()]
check(len(lakefiles) == 1, f"exactly one lakefile expected, found {lakefiles}")
licences = [p.name for p in ROOT.iterdir() if p.is_file() and re.fullmatch(
    r"(LICENSE|LICENCE|COPYING|UNLICENSE|OFL)(\.(md|markdown|txt))?", p.name, re.I)]
check(len(licences) == 1, f"exactly one licence file expected, found {licences}")

toolchain = (ROOT / "lean-toolchain").read_text().strip()
check(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(-rc\d+)?", toolchain) is not None,
      f"lean-toolchain must name a Lean release: {toolchain!r}")

# 2.1 Lean sources: module header, line caps, no symlinks
for path, rel in lean_sources():
    check(not path.is_symlink(), f"{rel}: .lean symbolic links are refused")
    text = path.read_text(encoding="utf-8")
    n_lines = text.count("\n") + (0 if text.endswith("\n") or not text else 1)
    check(n_lines <= 10_000, f"{rel}: {n_lines} lines (limit 10,000)")
    code = [l for l in text.splitlines() if l.strip() and not l.lstrip().startswith("--")]
    if rel.name != "lakefile.lean":
        check(bool(code) and code[0].strip() == "module", f"{rel}: must start with `module`")

# 2.3 comparator.json
cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
check(isinstance(cfg, dict), "comparator.json must contain one object")
required = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
check(required <= set(cfg), f"comparator.json misses {sorted(required - set(cfg))}")
extra = set(cfg) - required - {"definition_names", "enable_nanoda"}
check(not extra, f"comparator.json has unsupported keys {sorted(extra)}")
check(bool(cfg.get("theorem_names")) and all(isinstance(t, str) and t for t in cfg["theorem_names"]),
      "theorem_names must be a nonempty array of nonempty strings")
check(set(cfg.get("permitted_axioms", [])) <= {"propext", "Quot.sound", "Classical.choice"},
      "permitted_axioms may contain only propext, Quot.sound, Classical.choice")
check(cfg.get("challenge_module") != cfg.get("solution_module"), "Challenge and Solution must differ")
if cfg.get("definition_names"):
    warnings.append("definition_names is non-empty: these are definition HOLES filled by the "
                    "Solution; explain each intended value in the narrative")

# 2.2 Challenge limits and consistency with comparator.json
challenge = ROOT / (cfg["challenge_module"].replace(".", "/") + ".lean")
solution = ROOT / (cfg["solution_module"].replace(".", "/") + ".lean")
check(challenge.is_file() and solution.is_file(), "Challenge or Solution source not found")
ctext = challenge.read_text(encoding="utf-8")
stext = solution.read_text(encoding="utf-8")
c_lines, c_kib = ctext.count("\n"), len(ctext.encode()) / 1024
check(c_lines <= 1000 and c_kib <= 100, f"Challenge too large: {c_lines} lines, {c_kib:.1f} KiB")
if c_lines > 300 or c_kib > 32:
    warnings.append(f"Challenge is {c_lines} lines / {c_kib:.1f} KiB (Palomar warns above 300 / 32)")
declared = set(re.findall(r"^(?:theorem|lemma) (\S+)", ctext, flags=re.M))
listed = set(cfg["theorem_names"])
check(listed <= declared, f"listed but not stated in Challenge: {sorted(listed - declared)}")
if declared - listed:
    warnings.append(f"stated in Challenge but not compared: {sorted(declared - listed)}")
proved = set(re.findall(r"^(?:theorem|lemma) (\S+)", stext, flags=re.M))
check(listed <= proved, f"listed but not proved in Solution: {sorted(listed - proved)}")
check(re.search(r"\bsorry\b", re.sub(r"/-.*?-/", "", stext, flags=re.S)) is None,
      "Solution contains sorry")
check("native_decide" not in stext, "Solution uses native_decide (Lean.ofReduceBool)")
check(not re.search(r"^\s*axiom\s", stext, flags=re.M), "Solution declares an axiom")
imports = re.findall(r"^(?:public\s+)?import\s+(\S+)", ctext, flags=re.M)
check(all(i.split(".")[0] in {"Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq"}
          for i in imports), f"Challenge imports outside Lean core / Mathlib closure: {imports}")
defs = re.findall(r"^def (\S+)", ctext, flags=re.M)
lines = ctext.splitlines()
for i, line in enumerate(lines):
    if line.startswith("def "):
        check(i > 0 and lines[i - 1].rstrip().endswith("-/"),
              f"definition without docstring: {line.split()[1]}")

# 2.4 dependencies
manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
for pkg in manifest.get("packages", []):
    if pkg.get("type") == "git":
        check(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", pkg.get("url", "")) is not None,
              f"dependency {pkg.get('name')}: URL must be a public https://github.com/owner/repo")
        check(re.fullmatch(r"[0-9a-f]{40}", pkg.get("rev", "")) is not None,
              f"dependency {pkg.get('name')}: rev must be a full commit SHA")
check(not (ROOT / ".gitmodules").exists(), "Git submodules are not accepted")
compiled = (".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace")
for p in ROOT.rglob("*"):
    rel = p.relative_to(ROOT)
    if p.is_file() and p.suffix in compiled and ".lake" not in rel.parts and ".git" not in rel.parts:
        problems.append(f"compiled artifact committed: {rel}")

# 3. formalization.yaml
meta = yaml.safe_load((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
proj = meta.get("project", {})
check(isinstance(proj.get("name"), str) and 0 < len(proj["name"]) <= 300, "project.name: 1..300 chars")
check(isinstance(proj.get("description"), str) and 0 < len(proj["description"]) <= 10_000,
      "project.description: 1..10,000 chars")
for field in ("authors", "responsible_maintainers"):
    v = proj.get(field)
    check(isinstance(v, list) and v and all(isinstance(x, str) and x for x in v),
          f"project.{field}: nonempty list of names")
check(isinstance(proj.get("license"), str) and proj["license"], "project.license missing")
if licences and proj.get("license") == "Apache-2.0":
    check("Apache License" in (ROOT / licences[0]).read_text(encoding="utf-8")[:400],
          "licence file does not look like Apache-2.0")
cls = meta.get("classification", {})
check(isinstance(cls.get("arxiv"), list) and 1 <= len(cls["arxiv"]) <= 8, "classification.arxiv: 1..8")
check(len(cls.get("msc2020", [])) <= 8 and all(re.fullmatch(r"\d\d[A-Z-]\d\d|\d\d-\d\d|\d\d[A-Z]xx", c)
                                               for c in cls.get("msc2020", [])),
      "classification.msc2020: up to 8 five-character codes")
methods = meta.get("automation", {}).get("methods")
check(isinstance(methods, list) and methods and all(m.get("method") for m in methods),
      "automation.methods: nonempty list with a method each")
check(bool(meta.get("review", {}).get("status")), "review.status missing")
check("repository" not in meta or "substantive_formalization" in meta["repository"]
      or meta["repository"].get("role") == "substantive-development",
      "repository: omit it for a substantive development")
sources = meta.get("sources")
check(isinstance(sources, list) and bool(sources), "sources: nonempty list")
types = {"paper", "book", "web discussion", "folklore", "original-proof", "other"}
rels = {"formalizes", "adapts", "independently-proves", "background", "other"}
for s in sources or []:
    check(bool(s.get("title")), "a source has no title")
    check(s.get("relationship") in rels, f"source relationship not allowed: {s.get('relationship')}")
    check("type" not in s or s["type"] in types, f"source type not allowed: {s.get('type')}")
original = [s for s in sources or [] if s.get("type") == "original-proof"]
substantive = [s for s in sources or [] if s.get("relationship") in rels - {"background", "other"}]
if original:
    check(all(s["relationship"] == "other" for s in original) and not substantive,
          "original result: every source relationship must be background or other")
else:
    check(bool(substantive), "source-based result needs a formalizes/adapts/independently-proves source")

for w in warnings:
    print("warning:", w)
for p in problems:
    print("PROBLEM:", p)
print(f"\n{len(cfg['theorem_names'])} compared theorems, {len(defs)} definitions in the Challenge "
      f"({c_lines} lines, {c_kib:.1f} KiB); result origin: {'original' if original else 'source-based'}")
print("static checks:", "FAILED" if problems else "passed")
sys.exit(1 if problems else 0)
