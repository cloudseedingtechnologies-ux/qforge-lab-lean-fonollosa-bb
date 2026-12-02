# Re-checking

Requirements: Lean 4.36.0 and a Mathlib build compatible with it (replayed against Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). No lakefile is shipped; use any lake project that depends on that Mathlib.

1. Compile: `lake env lean lean/ANTIGRAVITY_AC2_1_FonollosaPruningSoundness.lean` (same for `..._BBCode_DX_Eq_DZ.lean`). Expect warnings only (unused variables, deprecated `push_neg`), no errors, no `sorry`. Each file ends with `#print axioms ...`; every line must list only `propext, Classical.choice, Quot.sound`.
2. Second kernel: `lean -o X.olean file.lean`, then `leanexport X -- <fully qualified declaration names>` (e.g. `AntigravityAC21BB.bb_code_dX_eq_dZ`), then `nanoda_bin` with a config permitting only those three axioms and `"unpermitted_axiom_hard_error": true`. Negative controls: remove `Classical.choice` or `propext` from the permitted list; nanoda must reject. **Check the export is not tiny**: files in a namespace can yield a vacuous export if declaration names are given unqualified. Our replay: 16.7 MB / 19.3 MB exports, 4,221 / 4,797 declarations checked.
3. Negative controls we ran on the BB file: replacing the last proof step by `sorry` (checker returns the sorry code); changing the `HZ` definition (compile error).
4. `python3 tools/check_ledger.py` and `python3 -m unittest discover -s tests`.

`replay/` holds our compile/nanoda logs and the three Sitjar-engine re-runs (N = 569, 570, 571).
