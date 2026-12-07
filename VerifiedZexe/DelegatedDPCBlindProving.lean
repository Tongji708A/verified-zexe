import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

namespace VerifiedZexe.DelegatedDPCBlindProving

/-!
Zexe (Bowe et al.) delegated proving.
The user holds `sk` and locally authorizes a statement bound to `memoHash`.
The untrusted worker receives only the rerandomized address
`pk_rand = pk + r_blind * G`, with `pk = sk * G`, over a commutative ring.
-/

/-- Address public key derived from the spending key. -/
def addressPk {R : Type} [CommRing R] (sk G : R) : R :=
  sk * G

/-- Rerandomized address sent to the worker. -/
def pkRand {R : Type} [CommRing R] (sk r_blind G : R) : R :=
  addressPk sk G + r_blind * G

/-- Blinded spending key that opens the rerandomized address. -/
def blindedSk {R : Type} [CommRing R] (sk r_blind : R) : R :=
  sk + r_blind

/-- Map that blinds the spending key by a fresh scalar. -/
def blindKey {R : Type} [CommRing R] (sk : R) : R → R :=
  fun r_blind => sk + r_blind

/-- Inverse map that removes a known spending key from a blinded scalar. -/
def unblindKey {R : Type} [CommRing R] (sk : R) : R → R :=
  fun s_blind => s_blind - sk

/-- Schnorr-style response `z = y + c * sk` for a local authorization proof. -/
def authResponse {R : Type} [CommRing R] (y c sk : R) : R :=
  y + c * sk

theorem rerandomized_key_homomorphism
    {R : Type} [CommRing R] (sk r_blind G : R) :
    (sk + r_blind) * G = sk * G + r_blind * G := by
  ring

theorem pkRand_eq_blinded_address
    {R : Type} [CommRing R] (sk r_blind G : R) :
    pkRand sk r_blind G = addressPk (blindedSk sk r_blind) G := by
  unfold pkRand addressPk blindedSk
  exact (rerandomized_key_homomorphism sk r_blind G).symm

/-- Adding `r_blind` is a bijection, so a uniform blind hides `sk`. -/
theorem blinding_masks_secret_bijection
    {R : Type} [CommRing R] (sk : R) :
    Function.LeftInverse (unblindKey sk) (blindKey sk) ∧
      Function.RightInverse (unblindKey sk) (blindKey sk) := by
  constructor
  · intro r_blind
    unfold unblindKey blindKey
    ring
  · intro s_blind
    unfold unblindKey blindKey
    ring

theorem memo_binding_locks_outputs
    (hashMemo : ℤ × ℤ → ℤ) (sn cmOut1 cmOut2 : ℤ)
    (hinj : Function.Injective hashMemo)
    (hEq : hashMemo (sn, cmOut1) = hashMemo (sn, cmOut2)) :
    cmOut1 = cmOut2 := by
  have hPair : (sn, cmOut1) = (sn, cmOut2) := hinj hEq
  exact congrArg Prod.snd hPair

theorem worker_cannot_swap_output_under_bound_memo
    (hashMemo : ℤ × ℤ → ℤ) (sn cmOut1 cmOut2 : ℤ)
    (hneq : cmOut1 ≠ cmOut2)
    (hinj : Function.Injective hashMemo) :
    hashMemo (sn, cmOut1) ≠ hashMemo (sn, cmOut2) := by
  intro hEq
  exact hneq (memo_binding_locks_outputs hashMemo sn cmOut1 cmOut2 hinj hEq)

theorem two_challenge_core_auth_extract
    {R : Type} [CommRing R] (y c1 c2 sk z1 z2 inv : R)
    (hz1 : z1 = y + c1 * sk) (hz2 : z2 = y + c2 * sk)
    (hinv : (c1 - c2) * inv = 1) :
    (z1 - z2) * inv = sk := by
  rw [hz1, hz2]
  calc
    (y + c1 * sk - (y + c2 * sk)) * inv = ((c1 - c2) * sk) * inv := by ring
    _ = sk * ((c1 - c2) * inv) := by ring
    _ = sk * 1 := by rw [hinv]
    _ = sk := by ring

theorem two_challenge_responses_extract
    {R : Type} [CommRing R] (y c1 c2 sk inv : R)
    (hinv : (c1 - c2) * inv = 1) :
    (authResponse y c1 sk - authResponse y c2 sk) * inv = sk := by
  unfold authResponse
  exact two_challenge_core_auth_extract y c1 c2 sk
    (y + c1 * sk) (y + c2 * sk) inv rfl rfl hinv

end VerifiedZexe.DelegatedDPCBlindProving
