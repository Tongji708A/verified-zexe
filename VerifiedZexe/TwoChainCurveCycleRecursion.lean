import Mathlib.Data.Int.Basic

namespace VerifiedZexe.TwoChainCurveCycleRecursion

/-!
Zexe (Bowe et al.) recursion over a 2-chain of pairing-friendly curves.
The BLS12-377 scalar prime `rInner` is defined to equal the SW6 base prime `qOuter`,
so an inner field element is already a single native wire in the outer circuit.
-/

/-- The two moduli of a curve cycle. Matching means `rInner = qOuter`. -/
structure CurveCycle where
  rInner : ℤ
  qOuter : ℤ

/-- The cycle used by Zexe: one shared prime for the inner scalar field and the outer base field. -/
def matchedCycle (p : ℤ) : CurveCycle where
  rInner := p
  qOuter := p

theorem matched_field_mod_idempotent
    (rInner qOuter x : ℤ) (h : rInner = qOuter) :
    (x % rInner) % qOuter = x % rInner := by
  rw [h]
  exact Int.emod_emod x qOuter

theorem matched_field_linear_comb_exact
    (rInner qOuter a b : ℤ) (h : rInner = qOuter) :
    ((a + b) % rInner) % qOuter = (a + b) % qOuter := by
  rw [h]
  exact Int.emod_emod (a + b) qOuter

/-- A native outer wire costs one constraint per gate. Non-native arithmetic
pays a bit-decomposition factor of at least two limbs per gate. -/
theorem native_wire_beats_nonnative_limbs
    (numGates bitDecompFactor : ℕ)
    (hFactor : bitDecompFactor ≥ 2) (hGates : numGates ≥ 1) :
    numGates < bitDecompFactor * numGates := by
  have hMul : bitDecompFactor * numGates ≥ 2 * numGates :=
    Nat.mul_le_mul_right numGates hFactor
  have hTwo : 2 * numGates = numGates + numGates := Nat.two_mul numGates
  omega

/-- One outer proof checks both inner predicate proofs by boolean conjunction. -/
theorem outer_verifier_aggregates_two_inner_proofs (ok1 ok2 : Bool) :
    (ok1 = true ∧ ok2 = true) ↔ (ok1 && ok2) = true :=
  Iff.of_eq (Bool.and_eq_true (a := ok1) (b := ok2)).symm

/-- Two residues in `{0, …, q - 1}` that agree modulo `q` are the same integer. -/
theorem exact_integer_lift_below_modulus
    (q x y : ℤ) (hq : q > 0)
    (h : 0 ≤ x ∧ x < q ∧ 0 ≤ y ∧ y < q ∧ x % q = y % q) :
    x = y := by
  rcases h with ⟨hx0, hxq, hy0, hyq, hmod⟩
  have hq0 : q ≠ 0 := by
    intro hzero
    have hqPos : (0 : ℤ) < q := hq
    omega
  have hx : x % q = x := Int.emod_eq_of_lt hx0 hxq
  have hy : y % q = y := Int.emod_eq_of_lt hy0 hyq
  have hnonneg : 0 ≤ x % q := Int.emod_nonneg x hq0
  omega

end VerifiedZexe.TwoChainCurveCycleRecursion
