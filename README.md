# Octonion composition orientations are the Hamming code [7,4,3]

Formally verified in Lean 4 with Mathlib (`Challenge.lean` states 13 results, `Solution.lean`
proves them; checked with `lake comparator`). Author: Jean-François Meneust. Licence: Apache-2.0.

## Setting

An *octonion product* on $\mathbb{R}^8$ is determined by the group $(\mathbb{Z}_2)^3$ (which
gives the index table $e_a \cdot e_b = \varepsilon(a,b) \, e_{a \oplus b}$) and a sign
cocycle $\varepsilon : \mathbb{Z}_2^3 \times \mathbb{Z}_2^3 \to \{+1,-1\}$.  The 7 lines of
the Fano plane PG(2, $\mathbb{F}_2$) can each be oriented $\pm 1$, giving $2^7 = 128$ sign
orientations.

## Main theorem — `comp_iff_hamming`

$$\varepsilon_\sigma \text{ is a composition algebra} \iff H \cdot \sigma = 0 \pmod{2}$$

where $H$ is the $3 \times 7$ parity-check matrix of the **Hamming code $[7,4,3]$**: its
columns are all 7 nonzero vectors of $\mathbb{F}_2^3$.

## Results (13 theorems)

| Category | Declarations |
|----------|-------------|
| Structural | `onLine_unique`, `linearity_lemma`, `parityH_columns_distinct`, `parityH_columns_nonzero` |
| Cocycle | `base_composition`, `ε₀_unit_and_norm`, `ε₀_values` |
| Derivation | `hamming_implies_comp`, `comp_implies_hamming` |
| Main + corollaries | `comp_iff_hamming`, `comp_count_16`, `hamming_min_dist_3`, `hamming_perfect` |

### Why the theorem holds (proof outline)

1. **Linearity lemma** (`linearity_lemma`): The standard cocycle $\varepsilon_0$
   satisfies composition. Flipping lines maps multiplication to $\mathbb{F}_2$-addition,
   making each composition constraint a **linear equation** over $\mathbb{F}_2$.

2. **Rank reduction**: The 168 composition constraints have rank 3 over
   $\mathbb{F}_2$.  The reduced matrix has all 7 nonzero columns of
   $\mathbb{F}_2^3$ (`parityH_columns_distinct`, `parityH_columns_nonzero`).

3. **Identification**: This is the defining property of the Hamming $[7,4,3]$
   parity-check matrix.

4. **Corollaries**: 16 codewords (`comp_count_16`), minimum distance 3
   (`hamming_min_dist_3`), perfect 1-error-correcting code (`hamming_perfect`).

### Structural link: Hadamard → Hamming

The parity-check matrix $H$ is the mod-2 reduction of the Walsh–Hadamard matrix
$H_8 = H_2^{\otimes 3}$, restricted to weight-1 rows and nonzero columns.  The
Hadamard matrix $S_H = H_2^{\otimes 2}$ generates the quaternion algebra;
at the next Cayley–Dickson doubling, $H_2^{\otimes 3} \pmod{2}$ selects the
composition orientations.

## Verify

```bash
lake exe cache get
lake build Challenge Solution
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
python3 scripts/palomar_static_checks.py
```

`.github/workflows/palomar-preflight.yml` runs Palomar's complete verification
on GitHub for the pushed commit.

**How the proofs go.** Structural lemmas (`onLine_unique`, `linearity_lemma`,
`parityH_columns_*`, `base_composition`, `ε₀_*`) use `decide` on small finite
types (Fin 7, Fin 8). The main theorem and corollaries enumerate all 128
orientations with `decide` at elevated `maxHeartbeats` (8M, about 40× the
default). No `native_decide`.

## Prior art and novelty

- The Fano plane structure of octonion multiplication is classical (Baez 2002,
  Conway–Smith 2003).
- The enumeration of 16 composition cocycles is implicit in Albuquerque–Majid (1999).
- **What appears to be new**: the explicit identification as the Hamming code $[7,4,3]$,
  the linearity lemma, and the error-correction interpretation.

## References

- Albuquerque, Majid, *Quasialgebra structure of the octonions*, J. Algebra **220** (1999), 188–224.
- Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205.
- Conway, Smith, *On Quaternions and Octonions*, A. K. Peters (2003).
- Hamming, *Error detecting and error correcting codes*, Bell Syst. Tech. J. **29** (1950), 147–160.
