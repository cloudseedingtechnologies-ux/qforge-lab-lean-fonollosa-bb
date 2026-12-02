# qforge-lab-lean-fonollosa-bb

Two small, **machine-checked Lean 4 developments** and one **partial computational ledger**, all produced by an automated research lane and then independently re-checked.

| part | what it is | status |
|---|---|---|
| `lean/ANTIGRAVITY_AC2_1_FonollosaPruningSoundness.lean` | Soundness lemmas for the symmetry reductions used when exhaustively searching Fonollosa's problem (see below) | Lean 4.36.0 compiles, 0 `sorry`, axioms = {propext, Classical.choice, Quot.sound}, accepted by the nanoda second kernel (4,221 declarations) |
| `lean/ANTIGRAVITY_AC2_1_BBCode_DX_Eq_DZ.lean` | `d_X = d_Z` for every bivariate-bicycle CSS code over any finite abelian group | same checks (4,797 declarations) |
| `data/fon10_per_modulus.csv` + `data/engine_logs/` | n = 10 Fonollosa search: no valid set for every modulus N = 569..640 | **partial**; computed with Sitjar's published engine, see caveats |

## The Fonollosa problem (credit)
`A ⊆ Z/N`, `|A| = n` is *valid* if the all-ones multiset is the only size-`n` multiset supported on `A` whose sum equals `sum(A)` (mod N). `N_min(n)` is the smallest modulus admitting a valid set.
Conjecture (Fonollosa, arXiv:2607.08366): `N_min(n) = 2^n − 2^⌊log2 n⌋`. **The computational method, the engine and the proved bound `N_min(10) ≥ 569`, plus exact `N_min(8) = 248` and `N_min(9) = 504`, are due to Sitjar (aiXiv:2611.01450; Zenodo 10.5281/zenodo.24228246).** This repo does not claim them.

## What the Lean files prove (statement-level, read by a human, not just `rc = 0`)
`FonollosaPruningSoundness.lean`, namespace `AntigravityAC21Fonollosa`, literal definition `ValidFonSet N n A` (no extra hypotheses, no assumed exhaustion):
1. `fonollosa_affine_invariance` — validity is invariant under `x ↦ u·x + t` (`u` a unit).
2. `fonollosa_zero_b2_insertion_equiv` — for a valid `m`-set `P` and `x ∉ P`, `insert x P` is *not* a valid `(m+1)`-set iff a specific sum is reachable (`t = 0` case) or one of the `t = 2..m+1` multiplicity-partition cases is reachable. This is the exact algebraic form of the insertion test an incremental DP uses.
3. `fonollosa_prime_coset_descent` — a valid set that is the image of `B ⊆ Z/M` under `y ↦ p·y` in `Z/(pM)` descends to a valid set in `Z/M`. (Only the zero coset is handled; other cosets follow by combining with 1.)
4. `fonollosa_two_prime_collapse` — if every pairwise difference of `A` is divisible by `p` or by `q`, then all differences are divisible by `p`, or all by `q`. (Purely a statement about the hypothesis; that this hypothesis holds for `N = p^a q^b` with no unit difference is **not** proved in Lean.)
5. `fonollosa_affine_forbidden_residue_soundness` — for `n ≥ 3`, a valid set with a unit difference has an affine image containing `{0, 1}` whose smallest third element `v2` is ≤ the rescaled residue of every other triple (justifies a symmetry-breaking rule).

`BBCode_DX_Eq_DZ.lean`, namespace `AntigravityAC21BB`: with `HX = [A|B]`, `HZ = [Bᵀ|Aᵀ]` over `F_2[G]`, `G` any finite abelian group, the map `σ(u,v) = (v(−·), u(−·))` is a weight-preserving involution that exchanges nontrivial X-logicals and Z-logicals; hence the sets of logical weights coincide and `bbDistX = bbDistZ` (both `sInf` over ℕ, so a code with no logicals gets 0 on both sides). Also proves CSS orthogonality for all such `A, B`.
This is a clean formalization of a standard symmetry fact; it is **not** a new result about codes.

## What the Lean files do NOT prove
* They do **not** formalize the n = 9 or n = 10 exhaustive searches, the C++ engine, or its normal-form/pruning implementation. The Lean file's docstring sentence "directly resolves the formal soundness gap" is too strong: it supplies lemmas for several of the reductions, not a verified search.
* Other docstring wording in the Lean files ("zero hypothesis-passing", exclamation marks) is the lane's style and is left verbatim for provenance (sha256 in `SHA256SUMS`). Names keep the `Antigravity` prefix for the same reason.

## The n = 10 ledger (`data/`)
`fon10_per_modulus.csv`: one row per modulus N = 569, 570, …, 640 (72 rows), each `EMPTY` (the engine found 0 valid 10-sets), `verify_fail = 0`, no overflow flag, node counts and per-level counts from the engine's own output, with the sha256 of the raw log in `data/engine_logs/`. Total 158,239,601,033 search nodes.
`python3 tools/check_ledger.py` re-checks contiguity, hashes and parsed fields (`tests/` has 4 planted-corruption negative controls).
Consequence *if the engine is correct*: no valid 10-set exists for N ≤ 640 given Sitjar's `N ≥ 569` and these rows, i.e. `N_min(10) ≥ 641`. The known upper bound candidate is the Fonollosa value 1,016 (Mersenne-type set), so **641..1015 remains open**.

Caveats:
* Correctness of the engine (a compiled program by Sitjar, sha256 `822a0ca1…b23b`, not redistributed here) and its pruning is **trusted, not verified**. Independent replay: moduli 569, 570 and 571 were re-run by us with the same binary and gave bit-identical node counts and per-level counts (`replay/`). That checks determinism, not correctness.
* The engine's reductions (gcd normal form, collapse, insertion DP) are of the same family as the Lean lemmas above, but nothing connects the binary to the Lean statements.
* No unpruned independent n = 10 search exists (it is infeasible); an unpruned reference was only run for n ≤ 7 by the lane's auditor.
* Not a proof of Fonollosa's conjecture. No claim beyond `N_min(10) ≥ 641`, conditional on the engine.

## Re-checking
See `CHECKING.md`. Short version: `lake env lean lean/<file>.lean` with Lean 4.36.0 + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; `python3 tools/check_ledger.py`; `python3 -m unittest discover -s tests`.

MIT licensed.
