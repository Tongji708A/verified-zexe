# Verified Zexe Decentralized Private Computation & 2-Chain Curve Cycles in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zexe/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zexe/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Zexe: Enabling Decentralized Private Computation* by Sean Bowe, Alessandro Chiesa, Matthew Green, Ian Miers, Pratyush Mishra, and Howard Wu (IEEE Symposium on Security and Privacy 2020, pp. 947–964 / [IACR ePrint 2018/962](https://eprint.iacr.org/2018/962)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Zexe** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **Foundational DPC Record Lifecycle (`RecordBirthDeathDPC.lean`)**: Formalizes Zexe's birth/death record model enabling arbitrary user-defined state machines to coexist privately on one ledger without revealing which predicates executed.
- **2-Chain Curve Field Matching (`TwoChainCurveCycleRecursion.lean`)**: Proves exact bijective embedding of inner verifier equations into outer circuit wires when `r_inner = q_outer` (`BLS12-377` / `SW6`), avoiding bit-decomposition overhead.
- **Blind Delegated Proving (`DelegatedDPCBlindProving.lean`)**: Proves zero-leakage rerandomization decoupling local spend-authority secrets from heavy outer recursive SNARK generation.
- **Cross-Prime Wrap-Around & Ledger Safety (`ZexeSoundnessExtractor.lean`)**: Exhibits an explicit modular wrap-around forgery when `r_inner > q_outer` without range guards, and proves inductive multi-asset DPC invariant preservation.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Foundational DPC transaction semantics enforcing simultaneous death predicates on inputs and birth predicates on outputs | `dpc_value_conservation_under_sum_pred`, `dpc_two_tx_chain_conservation`, `dummy_record_flag_bypasses_death_safely`, `distinct_nullifiers_prevent_double_consume`, `predicate_privacy_indistinguishable_arity` | [`RecordBirthDeathDPC.lean`](VerifiedZexe/RecordBirthDeathDPC.lean) |
| Exact scalar/base field matching `|𝔽_r(E_inner)| = |𝔽_q(E_outer)|` eliminating non-native modular reductions in one-layer recursion | `matched_field_mod_idempotent`, `matched_field_linear_comb_exact`, `native_wire_beats_nonnative_limbs`, `outer_verifier_aggregates_two_inner_proofs`, `exact_integer_lift_below_modulus` | [`TwoChainCurveCycleRecursion.lean`](VerifiedZexe/TwoChainCurveCycleRecursion.lean) |
| Splitting secret-key authorization (`core proof`) from untrusted worker predicate wrapping (`outer proof`) with randomized blinding | `rerandomized_key_homomorphism`, `pkRand_eq_blinded_address`, `blinding_masks_secret_bijection`, `memo_binding_locks_outputs`, `worker_cannot_swap_output_under_bound_memo`, `two_challenge_core_auth_extract`, `two_challenge_responses_extract` | [`DelegatedDPCBlindProving.lean`](VerifiedZexe/DelegatedDPCBlindProving.lean) |
| Mismatched scalar/base prime wrap-around forgery counterexample and inductive custom-predicate ledger safety | `mismatched_prime_wraparound_forgery`, `unbound_memo_output_hijack_counterexample`, `matched_prime_eliminates_false_zero`, `dpc_custom_supply_inductive`, `matched_cycle_zero_tests_agree` | [`ZexeSoundnessExtractor.lean`](VerifiedZexe/ZexeSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Scalar/Base Field Mismatch Wrap-Around When `r_inner ≠ q_outer` ([`ZexeSoundnessExtractor.lean`](VerifiedZexe/ZexeSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Verifying an `𝔽_{r_inner}` equation inside an `𝔽_{q_outer}` circuit with `r_inner > q_outer` reduces values modulo `q_outer`, letting `x = q_outer ≠ 0 (mod r_inner)` masquerade as `0`!
   - **Our Solution**: We construct a concrete two-prime mismatch forgery and prove exact equivalence under `Zexe`'s `r_inner = q_outer` 2-chain construction.
2. **Replay of Unbound Local Authorization Proof Across Different Predicate Payloads ([`DelegatedDPCBlindProving.lean`](VerifiedZexe/DelegatedDPCBlindProving.lean))**:
   - **Open Problem During Verification**: If the local core proof signs only nullifiers without committing to output record commitments `cm_out`, a malicious worker swaps output recipients!
   - **Our Solution**: We prove transaction-wide payload binding when `txMemoHash` locks `(sn_in, cm_out)`.

## Scope

This repository mechanizes DPC birth/death record transitions, `BLS12-377`/`SW6` field-matched recursion, delegated proving rerandomization, and cross-field soundness of Zexe.

## Axiom Audit

[`VerifiedZexe/Audit/Axioms.lean`](VerifiedZexe/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZexe/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zexe,
  author       = {Xu, Hao},
  title        = {{Verified Zexe}: A {Lean~4} Formalization of {DPC} Birth/Death Predicates, {BLS12-377}/{SW6} 2-Chain Curve Matching, Delegated Blind Proving, and Cross-Field Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zexe}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Zexe: Enabling Decentralized Private Computation* by Sean Bowe, Alessandro Chiesa, Matthew Green, Ian Miers, Pratyush Mishra, and Howard Wu (IEEE Symposium on Security and Privacy 2020, pp. 947–964 / [IACR ePrint 2018/962](https://eprint.iacr.org/2018/962)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
