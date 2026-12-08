module

public import Mathlib

/-!
# Composition orientations of the Fano plane = Hamming [7,4,3] code

The 7 lines of PG(2, F₂) can each be oriented ±1 (128 total).
Each orientation defines a twisted group algebra of Z₂³.

**Main theorem** (`Fano.comp_iff_hamming`): σ is composition ⟺ H · σ = 0 (mod 2),
where H is the 3×7 parity-check matrix of the Hamming [7,4,3] code.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false

@[expose] public section

/-- XOR on `Fin 8`, implementing the group operation of Z₂³. -/
def Fano.xor8 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The 7 Fano lines (a, b, a⊕b) with a < b < a⊕b. -/
def Fano.fanoLine : Fin 7 → Fin 8 × Fin 8 × Fin 8
  | 0 => (1, 2, 3)
  | 1 => (1, 4, 5)
  | 2 => (1, 6, 7)
  | 3 => (2, 4, 6)
  | 4 => (2, 5, 7)
  | 5 => (3, 4, 7)
  | 6 => (3, 5, 6)

/-- Standard octonion sign cocycle from Cayley-Dickson doubling.
    `Fano.ε₀ a b` is the sign in `e_a · e_b = ε₀(a,b) · e_{a⊕b}`. -/
def Fano.ε₀ : Fin 8 → Fin 8 → Int
  | 0, 0 =>  1 | 0, 1 =>  1 | 0, 2 =>  1 | 0, 3 =>  1
  | 0, 4 =>  1 | 0, 5 =>  1 | 0, 6 =>  1 | 0, 7 =>  1
  | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  1 | 1, 3 => -1
  | 1, 4 =>  1 | 1, 5 => -1 | 1, 6 => -1 | 1, 7 =>  1
  | 2, 0 =>  1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 =>  1
  | 2, 4 =>  1 | 2, 5 =>  1 | 2, 6 => -1 | 2, 7 => -1
  | 3, 0 =>  1 | 3, 1 =>  1 | 3, 2 => -1 | 3, 3 => -1
  | 3, 4 =>  1 | 3, 5 => -1 | 3, 6 =>  1 | 3, 7 => -1
  | 4, 0 =>  1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1
  | 4, 4 => -1 | 4, 5 =>  1 | 4, 6 =>  1 | 4, 7 =>  1
  | 5, 0 =>  1 | 5, 1 =>  1 | 5, 2 => -1 | 5, 3 =>  1
  | 5, 4 => -1 | 5, 5 => -1 | 5, 6 => -1 | 5, 7 =>  1
  | 6, 0 =>  1 | 6, 1 =>  1 | 6, 2 =>  1 | 6, 3 => -1
  | 6, 4 => -1 | 6, 5 =>  1 | 6, 6 => -1 | 6, 7 => -1
  | 7, 0 =>  1 | 7, 1 => -1 | 7, 2 =>  1 | 7, 3 =>  1
  | 7, 4 => -1 | 7, 5 => -1 | 7, 6 =>  1 | 7, 7 => -1

/-- Whether the unordered pair {a, b} lies on Fano line ℓ. -/
def Fano.onLine (ℓ : Fin 7) (a b : Fin 8) : Bool :=
  let (p, q, r) := Fano.fanoLine ℓ
  decide ((a = p ∧ b = q) ∨ (a = q ∧ b = r) ∨ (a = r ∧ b = p) ∨
          (a = q ∧ b = p) ∨ (a = r ∧ b = q) ∨ (a = p ∧ b = r))

/-- Number of flipped lines containing pair (a, b). -/
def Fano.flipCount (σ : Fin 7 → Bool) (a b : Fin 8) : Nat :=
  ((Finset.univ : Finset (Fin 7)).filter fun ℓ => σ ℓ && Fano.onLine ℓ a b).card

/-- The cocycle for orientation σ: ε₀ with signs flipped on selected lines. -/
def Fano.ε (σ : Fin 7 → Bool) (a b : Fin 8) : Int :=
  if Fano.flipCount σ a b % 2 = 1 then -Fano.ε₀ a b else Fano.ε₀ a b

/-- σ is composition iff all cross-matrices vanish. -/
def Fano.isComp (σ : Fin 7 → Bool) : Bool :=
  decide (∀ a b i : Fin 8, a ≠ b →
    Fano.ε σ a i * Fano.ε σ b (Fano.xor8 i (Fano.xor8 a b)) +
    Fano.ε σ b i * Fano.ε σ a (Fano.xor8 i (Fano.xor8 a b)) = 0)

/-- Parity-check matrix H of the [7,4,3] Hamming code.
    Columns are the 7 nonzero vectors of F₂³, ordered to match `Fano.fanoLine`. -/
def Fano.parityH : Fin 3 → Fin 7 → Bool
  | 0, 0 => false | 0, 1 => true  | 0, 2 => true  | 0, 3 => true
  | 0, 4 => true  | 0, 5 => false | 0, 6 => false
  | 1, 0 => true  | 1, 1 => false | 1, 2 => true  | 1, 3 => true
  | 1, 4 => false | 1, 5 => true  | 1, 6 => false
  | 2, 0 => true  | 2, 1 => true  | 2, 2 => false | 2, 3 => true
  | 2, 4 => false | 2, 5 => false | 2, 6 => true

/-- Syndrome bit: (H · σ)_r mod 2. -/
def Fano.syndromeBit (σ : Fin 7 → Bool) (r : Fin 3) : Bool :=
  ((Finset.univ : Finset (Fin 7)).filter fun c => Fano.parityH r c && σ c).card % 2 == 1

/-- σ is a Hamming codeword iff all syndrome bits vanish. -/
def Fano.isHamming (σ : Fin 7 → Bool) : Bool :=
  decide (∀ r : Fin 3, Fano.syndromeBit σ r = false)

/-- The 16 codewords of the Hamming [7,4,3] code, listed explicitly.
    Weight distribution: {0:1, 3:7, 4:7, 7:1}. -/
def Fano.hammingList : List (Fin 7 → Bool) :=
  [ fun | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false
  , fun | 0 => false | 1 => false | 2 => false | 3 => true  | 4 => true  | 5 => true  | 6 => true
  , fun | 0 => false | 1 => false | 2 => true  | 3 => false | 4 => true  | 5 => true  | 6 => false
  , fun | 0 => false | 1 => false | 2 => true  | 3 => true  | 4 => false | 5 => false | 6 => true
  , fun | 0 => false | 1 => true  | 2 => false | 3 => false | 4 => true  | 5 => false | 6 => true
  , fun | 0 => false | 1 => true  | 2 => false | 3 => true  | 4 => false | 5 => true  | 6 => false
  , fun | 0 => false | 1 => true  | 2 => true  | 3 => false | 4 => false | 5 => true  | 6 => true
  , fun | 0 => false | 1 => true  | 2 => true  | 3 => true  | 4 => true  | 5 => false | 6 => false
  , fun | 0 => true  | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true  | 6 => true
  , fun | 0 => true  | 1 => false | 2 => false | 3 => true  | 4 => true  | 5 => false | 6 => false
  , fun | 0 => true  | 1 => false | 2 => true  | 3 => false | 4 => true  | 5 => false | 6 => true
  , fun | 0 => true  | 1 => false | 2 => true  | 3 => true  | 4 => false | 5 => true  | 6 => false
  , fun | 0 => true  | 1 => true  | 2 => false | 3 => false | 4 => true  | 5 => true  | 6 => false
  , fun | 0 => true  | 1 => true  | 2 => false | 3 => true  | 4 => false | 5 => false | 6 => true
  , fun | 0 => true  | 1 => true  | 2 => true  | 3 => false | 4 => false | 5 => false | 6 => false
  , fun | 0 => true  | 1 => true  | 2 => true  | 3 => true  | 4 => true  | 5 => true  | 6 => true
  ]

-- ═══════════════════════════════════════════════════
-- Decomposition lemmas (reduce heartbeat cost ÷8)
-- ═══════════════════════════════════════════════════

theorem Fano.isHamming_iff_mem :
    ∀ σ : Fin 7 → Bool, Fano.isHamming σ = true ↔ σ ∈ Fano.hammingList := by sorry

theorem Fano.isComp_of_hammingList :
    ∀ σ : Fin 7 → Bool, σ ∈ Fano.hammingList → Fano.isComp σ = true := by sorry

theorem Fano.not_isComp_of_not_isHamming :
    ∀ σ : Fin 7 → Bool, Fano.isHamming σ = false → Fano.isComp σ = false := by sorry

-- ═══════════════════════════════════════════════════
-- Structural lemmas
-- ═══════════════════════════════════════════════════

theorem Fano.onLine_unique :
    ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
      ((Finset.univ : Finset (Fin 7)).filter (Fano.onLine · a b)).card = 1 := by sorry

theorem Fano.linearity_lemma :
    ∀ a b i : Fin 8, a ≠ b →
      let j := Fano.xor8 i (Fano.xor8 a b)
      Fano.ε₀ a i * Fano.ε₀ b j + Fano.ε₀ b i * Fano.ε₀ a j = 0 := by sorry

theorem Fano.parityH_columns_distinct :
    ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ →
      (Fano.parityH 0 c₁, Fano.parityH 1 c₁, Fano.parityH 2 c₁) ≠
      (Fano.parityH 0 c₂, Fano.parityH 1 c₂, Fano.parityH 2 c₂) := by sorry

theorem Fano.parityH_columns_nonzero :
    ∀ c : Fin 7, (Fano.parityH 0 c, Fano.parityH 1 c, Fano.parityH 2 c) ≠
      (false, false, false) := by sorry

theorem Fano.base_composition :
    Fano.isComp (fun _ => false) = true := by sorry

theorem Fano.ε₀_unit_and_norm :
    (∀ b : Fin 8, Fano.ε₀ 0 b = 1) ∧
    (∀ a : Fin 8, Fano.ε₀ a 0 = 1) ∧
    (∀ a : Fin 8, a ≠ 0 → Fano.ε₀ a a = -1) := by sorry

theorem Fano.ε₀_values :
    ∀ a b : Fin 8, Fano.ε₀ a b = 1 ∨ Fano.ε₀ a b = -1 := by sorry

-- ═══════════════════════════════════════════════════
-- Main theorems (derived from decomposition lemmas)
-- ═══════════════════════════════════════════════════

theorem Fano.hamming_implies_comp :
    ∀ σ : Fin 7 → Bool, Fano.isHamming σ = true → Fano.isComp σ = true := by sorry

theorem Fano.comp_implies_hamming :
    ∀ σ : Fin 7 → Bool, Fano.isComp σ = true → Fano.isHamming σ = true := by sorry

theorem Fano.comp_iff_hamming :
    ∀ σ : Fin 7 → Bool, Fano.isComp σ = Fano.isHamming σ := by sorry

theorem Fano.comp_count_16 :
    ((Finset.univ : Finset (Fin 7 → Bool)).filter (Fano.isComp · = true)).card = 16 := by sorry

theorem Fano.hamming_min_dist_3 :
    ∀ σ : Fin 7 → Bool, Fano.isHamming σ = true → σ ≠ (fun _ => false) →
      3 ≤ ((Finset.univ : Finset (Fin 7)).filter fun i => σ i = true).card := by sorry

theorem Fano.hamming_perfect :
    ∀ w : Fin 7 → Bool,
      Fano.isHamming w = true ∨
      ((Finset.univ : Finset (Fin 7)).filter
        fun ℓ => Fano.isHamming (Function.update w ℓ (!w ℓ))).card = 1 := by sorry

end
