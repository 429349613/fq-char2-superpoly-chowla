# Part63EvenPrimePhase verification summary

- Source file `lean/SuperPolyChar2/Part63EvenPrimePhase.lean` (228 lines).
- Original checkpoint SHA-256: `2b5cbde621c69e86caedeb85af7233c308e87034cf38867d8d1af837a701ee6c`.
- Restored SHA-256 (matched before and after the interruption): `1e9676007f340f30965e67f7961677e58f221bf5f626835a33cef266125c0cdd`.
- Only source changes after the checkpoint: line 219 `if_pos hab` to `ite_eq_left hab`, and line 224 `if_neg hab` to `ite_eq_right hab`. No theorem statement, estimate or proof argument was changed.
- First single-input dependency-concatenation run in Lean 4.36: all 14 of this module's public theorem axiom outputs contained only `[propext, Classical.choice, Quot.sound]`. **The combined run itself exited 1**: a normally module-private `Part42c.F` alias was visible after concatenation, producing an ambiguity for `F` in the older Part53FiniteGaussCRT and a missing downstream `phase_two_factors`; this module also had two deprecation warnings treated as errors (the two edits above). No other errors were reported for this module. The second single-input run, using the actual Part42c .olean, was interrupted before a result was collected. This summary records the available diagnostic evidence.
- A successful Lake build of this module remains unconfirmed. The recheck commands below require the matching Lean 4.36 project and its dependencies.

## Scope
The top-coefficient trace agrees with both genuine Laurent phases, including the binary specialization. A nonzero common trace scale yields a bound of twice the square root of the residue cardinality for all pairs other than the zero pair. Exactly one vanishing coefficient gives −1, both zero give the residue cardinality minus one. The additional square root in the uniform factor is charged only for simultaneous divisibility. No CRT assembly or global twin-prime estimate is asserted by this module.

## Recheck commands (in the Lean project root)
```sh
export LEAN_NUM_THREADS=1
lake --wfail build SuperPolyChar2.Part63EvenPrimePhase
{ echo 'import SuperPolyChar2.Part63EvenPrimePhase'; sed -nE 's/^theorem ([^ ]+) .*/#print axioms SuperPolyChar2.Part63.\1/p' SuperPolyChar2/Part63EvenPrimePhase.lean; } | lake env lean --stdin
```

## 14 declarations observed in the first axiom listing
- `SuperPolyChar2.Part63.laurent_top_digit`
- `SuperPolyChar2.Part63.even_prime_phase_mk`
- `SuperPolyChar2.Part63.even_prime_phase_laurent`
- `SuperPolyChar2.Part63.even_residue_bit_detect`
- `SuperPolyChar2.Part63.even_prime_phase_eq_primeSign`
- `SuperPolyChar2.Part63.even_prime_phase_eq_binary`
- `SuperPolyChar2.Part63.even_prime_phase_trace`
- `SuperPolyChar2.Part63.even_prime_complete_as_kloosterman`
- `SuperPolyChar2.Part63.even_prime_complete_right_zero`
- `SuperPolyChar2.Part63.even_prime_complete_left_zero`
- `SuperPolyChar2.Part63.even_prime_complete_both_zero`
- `SuperPolyChar2.Part63.even_prime_complete_bound_or_one_zero`
- `SuperPolyChar2.Part63.even_prime_complete_bound_mk`
- `SuperPolyChar2.Part63.even_prime_complete_bound_all`
