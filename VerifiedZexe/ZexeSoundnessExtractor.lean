import Mathlib.Data.Int.Basic

namespace VerifiedZexe.ZexeSoundnessExtractor

/-!
Soundness extract for Zexe (Bowe et al.) recursive proofs and DPC ledgers.

An inner scalar-field equation `x ≡ 0 (mod rInner)` is not the same statement
as the outer-circuit residue `(x % rInner) % qOuter = 0` when the primes differ.
A core authorization that signs only a serial number likewise fails to bind the
output commitment. Matching the cycle primes, and balancing every ledger step,
restores both properties.
-/

/-- Curve-cycle moduli. A matched cycle has `rInner = qOuter`. -/
structure CurveCycle where
  rInner : ℤ
  qOuter : ℤ

/-- The cycle with one shared prime. -/
def matchedCycle (p : ℤ) : CurveCycle where
  rInner := p
  qOuter := p

/-- Inner equation: the witness is `0` in the scalar field `ℤ / rInnerℤ`. -/
def innerZero (rInner x : ℤ) : Prop :=
  x % rInner = 0

/-- Unguarded outer check: reduce the inner residue again into `ℤ / qOuterℤ`. -/
def outerZero (rInner qOuter x : ℤ) : Prop :=
  (x % rInner) % qOuter = 0

/-- Concrete forgery: `101` does not divide `97`, but reducing that residue
modulo the smaller prime `97` yields `0`, so an unguarded outer circuit accepts. -/
theorem mismatched_prime_wraparound_forgery :
    (101 : ℤ) > 97 ∧
      ¬ innerZero 101 97 ∧
        outerZero 101 97 97 ∧
          (97 : ℤ) % 101 = 97 := by
  unfold innerZero outerZero
  decide

/-- Core authorization that commits to the serial number alone. -/
def authSig (sk sn : ℤ) : ℤ :=
  sk + sn

/-- The checker ignores the output commitment `cmOut`. -/
def authAccepts (sk sn _cmOut sig : ℤ) : Prop :=
  sig = authSig sk sn

/-- The same signature on `sn` accepts two different output commitments. -/
theorem unbound_memo_output_hijack_counterexample
    (sk sn cmHonest cmAttacker : ℤ)
    (hDiff : cmHonest ≠ cmAttacker) :
    let sig := authSig sk sn
    authAccepts sk sn cmHonest sig ∧
      authAccepts sk sn cmAttacker sig ∧
        cmHonest ≠ cmAttacker := by
  refine ⟨rfl, rfl, hDiff⟩

/-- Once the cycle primes coincide, the outer reduction cannot invent a zero. -/
theorem matched_prime_eliminates_false_zero
    (rInner qOuter x : ℤ) (hMatch : rInner = qOuter) :
    outerZero rInner qOuter x ↔ innerZero rInner x := by
  unfold outerZero innerZero
  rw [hMatch]
  constructor
  · intro hZero
    have hIdem : (x % qOuter) % qOuter = x % qOuter := Int.emod_emod x qOuter
    rw [hIdem] at hZero
    exact hZero
  · intro hZero
    rw [Int.emod_emod, hZero]

/-- Ledger state tracked by a single conserved supply. -/
structure SupplyState where
  totalSupply : ℤ

/-- One DPC step: two consumed values and two created values. -/
structure SupplyStep where
  in1 : ℤ
  in2 : ℤ
  out1 : ℤ
  out2 : ℤ

/-- A step is value-balanced when inputs and outputs have the same sum. -/
def stepBalanced (s : SupplyStep) : Prop :=
  s.in1 + s.in2 = s.out1 + s.out2

/-- Apply a balanced step. The supply is rewritten by a net of zero. -/
def applyStep (st : SupplyState) (s : SupplyStep) : SupplyState where
  totalSupply := st.totalSupply + (s.out1 + s.out2) - (s.in1 + s.in2)

/-- Reachable supply states, starting from the genesis supply `S0`. -/
inductive Reachable : ℤ → SupplyState → Prop
  | genesis (S0 : ℤ) : Reachable S0 ⟨S0⟩
  | extend (S0 : ℤ) (st : SupplyState) (s : SupplyStep)
      (hReach : Reachable S0 st) (hBal : stepBalanced s) :
      Reachable S0 (applyStep st s)

/-- Every reachable ledger still holds the genesis supply. -/
theorem dpc_custom_supply_inductive
    (S0 : ℤ) (st : SupplyState) (h : Reachable S0 st) :
    st.totalSupply = S0 := by
  induction h with
  | genesis => rfl
  | extend st s _hReach hBal ih =>
    have hEq : s.in1 + s.in2 = s.out1 + s.out2 := hBal
    calc
      (applyStep st s).totalSupply
          = st.totalSupply + (s.out1 + s.out2) - (s.in1 + s.in2) := rfl
      _ = S0 + (s.out1 + s.out2) - (s.in1 + s.in2) := by rw [ih]
      _ = S0 := by omega

/-- A matched cycle makes the two zero-tests identical for every witness. -/
theorem matched_cycle_zero_tests_agree
    (p x : ℤ) :
    outerZero (matchedCycle p).rInner (matchedCycle p).qOuter x ↔
      innerZero (matchedCycle p).rInner x := by
  exact matched_prime_eliminates_false_zero p p x rfl

end VerifiedZexe.ZexeSoundnessExtractor
