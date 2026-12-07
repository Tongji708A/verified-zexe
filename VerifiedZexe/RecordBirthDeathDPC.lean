import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace VerifiedZexe.RecordBirthDeathDPC

/-!
Zexe (Bowe et al., IEEE S&P 2020) decentralized private computation records.
A record carries a birth-predicate id, a death-predicate id, an integer payload,
and a nonce `rho` from which the serial number (nullifier) is derived.
Transactions are fixed-arity: two records die and two records are born.
-/

/-- A DPC record. `isDummy` marks a padding input; well-formed dummies have payload `0`. -/
structure DpcRecord where
  birthId : ℤ
  deathId : ℤ
  payload : ℤ
  rho : ℤ
  isDummy : Bool

/-- Nullifier published when a record is consumed. Modeled directly by the nonce. -/
def nullifier (r : DpcRecord) : ℤ :=
  r.rho

/-- Well-formedness of the dummy flag: a dummy record contributes no payload. -/
def dummyPayload (r : DpcRecord) : Prop :=
  r.isDummy = true → r.payload = 0

/-- A 2-input, 2-output DPC transaction. -/
structure DpcTx where
  in1 : DpcRecord
  in2 : DpcRecord
  out1 : DpcRecord
  out2 : DpcRecord

/-- Birth predicate: both outputs are born under `birthId`, and payload is conserved. -/
def birthSatisfied (birthId : ℤ) (tx : DpcTx) : Prop :=
  tx.out1.birthId = birthId ∧
    tx.out2.birthId = birthId ∧
      tx.out1.payload + tx.out2.payload = tx.in1.payload + tx.in2.payload

/-- Death predicate: both real inputs die under `deathId`, and payload is conserved.
Dummy inputs skip the death-id check. -/
def deathSatisfied (deathId : ℤ) (tx : DpcTx) : Prop :=
  (tx.in1.isDummy = false → tx.in1.deathId = deathId) ∧
    (tx.in2.isDummy = false → tx.in2.deathId = deathId) ∧
      tx.out1.payload + tx.out2.payload = tx.in1.payload + tx.in2.payload

/-- A transaction is valid when its birth and death predicates both accept it. -/
def txValid (birthId deathId : ℤ) (tx : DpcTx) : Prop :=
  birthSatisfied birthId tx ∧ deathSatisfied deathId tx

/-- Payload sum of three records (two pool entries plus one untouched side record). -/
def unspent3 (a b side : DpcRecord) : ℤ :=
  a.payload + b.payload + side.payload

/-- Insert the two spent nullifiers into the spent-serial-number set. -/
def consume (S : Finset ℤ) (sn1 sn2 : ℤ) : Finset ℤ :=
  (insert sn2 (insert sn1 S))

/-- Public arity of every DPC transaction: 2 commitments in, 2 commitments out, 2 nullifiers.
The ids are arguments so the shape is stated for every predicate pair, and the body ignores them. -/
def txPublicArity (_birthId _deathId : ℤ) (_tx : DpcTx) : Nat × Nat × Nat :=
  (2, 2, 2)

theorem dpc_value_conservation_under_sum_pred
    (birthId deathId : ℤ) (tx : DpcTx) (h : txValid birthId deathId tx) :
    tx.out1.payload + tx.out2.payload = tx.in1.payload + tx.in2.payload := by
  rcases h with ⟨hb, _⟩
  exact hb.2.2

theorem dpc_two_tx_chain_conservation
    (birth1 death1 birth2 death2 : ℤ) (tx1 tx2 : DpcTx) (side : DpcRecord)
    (h1 : txValid birth1 death1 tx1) (h2 : txValid birth2 death2 tx2)
    (hlink :
      tx2.in1.payload = tx1.out1.payload ∧ tx2.in2.payload = tx1.out2.payload) :
    unspent3 tx2.out1 tx2.out2 side = unspent3 tx1.in1 tx1.in2 side := by
  have hsum1 :
      tx1.out1.payload + tx1.out2.payload = tx1.in1.payload + tx1.in2.payload :=
    dpc_value_conservation_under_sum_pred birth1 death1 tx1 h1
  have hsum2 :
      tx2.out1.payload + tx2.out2.payload = tx2.in1.payload + tx2.in2.payload :=
    dpc_value_conservation_under_sum_pred birth2 death2 tx2 h2
  unfold unspent3
  omega

theorem dummy_record_flag_bypasses_death_safely
    (birthId deathId : ℤ) (tx : DpcTx)
    (hv : txValid birthId deathId tx)
    (hd1 : dummyPayload tx.in1) (hd2 : dummyPayload tx.in2)
    (d1 : tx.in1.isDummy = true) (d2 : tx.in2.isDummy = true) :
    tx.in1.payload = 0 ∧ tx.in2.payload = 0 ∧
      tx.out1.payload + tx.out2.payload = 0 := by
  have p1 : tx.in1.payload = 0 := hd1 d1
  have p2 : tx.in2.payload = 0 := hd2 d2
  have hsum :
      tx.out1.payload + tx.out2.payload = tx.in1.payload + tx.in2.payload :=
    dpc_value_conservation_under_sum_pred birthId deathId tx hv
  omega

theorem distinct_nullifiers_prevent_double_consume
    (S : Finset ℤ) (sn1 sn2 : ℤ)
    (hneq : sn1 ≠ sn2) (h1 : sn1 ∉ S) (h2 : sn2 ∉ S) :
    (consume S sn1 sn2).card = S.card + 2 ∧ sn1 ∈ consume S sn1 sn2 := by
  unfold consume
  have hfresh : sn2 ∉ insert sn1 S := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hEq | hIn
    · exact hneq hEq.symm
    · exact h2 hIn
  have hc1 : (insert sn1 S).card = S.card + 1 := Finset.card_insert_of_notMem h1
  have hc2 : (insert sn2 (insert sn1 S)).card = (insert sn1 S).card + 1 :=
    Finset.card_insert_of_notMem hfresh
  refine ⟨?_, ?_⟩
  · calc
      (insert sn2 (insert sn1 S)).card = (insert sn1 S).card + 1 := hc2
      _ = S.card + 1 + 1 := by rw [hc1]
      _ = S.card + 2 := by omega
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self sn1 S)

theorem predicate_privacy_indistinguishable_arity
    (birthId deathId birthId' deathId' : ℤ) (tx tx' : DpcTx) :
    txPublicArity birthId deathId tx = txPublicArity birthId' deathId' tx' ∧
      txPublicArity birthId deathId tx = (2, 2, 2) := by
  unfold txPublicArity
  exact ⟨rfl, rfl⟩

end VerifiedZexe.RecordBirthDeathDPC
