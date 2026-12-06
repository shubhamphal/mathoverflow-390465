# mathoverflow-390465

Lean 4 formalization resolving [MathOverflow question 390465](https://mathoverflow.net/questions/390465) (posed by Vladimir Dotsenko, April 18, 2021) on the Chevalley-Eilenberg cup-product cohomology algebra of the maximal nilpotent subalgebra of a finite-dimensional split semisimple Lie algebra and its explicit minimal graded presentation in type `A`.

## Main results

- **Universal split-semisimple cup-product algebra and invariants** (`semisimple_cohomology_iso_inversionAlgebra`, `splitSemisimple_cohomology_structure`, `isAddBiconvex_iff_existsUnique_weylInvSet`, `inversionAlgebra_flip_iso`, `soOdd_spEven_nilradical_noniso`, `inversionAlgebra_poincareDuality`, `inversionAlgebra_cupLength_eq_rank`, `inversionAlgebra_minimalGenerators`, `inversionAlgebra_degOne_subalgebra_finrank`): proves `H^*(n, K) ~= I_K(Phi, Delta)` as `N`-graded `K`-algebras over every field `K` of characteristic `0` via an algebraic Kostant Laplacian and additive biconvexity, together with Langlands-dual invariance contrasted with `n(so_{2n+1}(K)) !~= n(sp_{2n}(K))` for all `n >= 3` and `char(K) != 2`, Poincare duality, exact cup-length `rk(g)`, unique minimal homogeneous generation by additively indecomposable Weyl elements, and Dynkin-independent-set dimension of `<H^1>` (Fibonacci `F_{n+1}` for `sl_n`, `sln_degOne_subalgebra_finrank_fib`).
- **Good-characteristic type-`A` minimal graded presentation** (`tripleDefect_le`, `sln_cohomology_iso_permInversionAlgebra`, `card_genIndex`, `isIndecompPerm_iff_existsUnique_genIndex`, `presentedAlgebra_iso_permInversionAlgebra`, `mathoverflow_390465`, `mathoverflow_390465_charZero`): establishes `H^*(n_n(K), K) ~= P_K(n) ~= Lambda_K(G_n) / (R_n)` for all `n >= 2` and every field `K` with `char(K) = 0` or `char(K) > floor(n(n^2 - 1)/24)`, with minimal generators `G_n` indexed by inflated non-identity simple permutations (`|G_n| = sum_{r=2}^n C(n + 1, r + 1) s_r`) and defining relations `R_n = R_1 union R_2 union R_3` consisting of incompatible-pair monomials, `C(n + 1, 4)` signed four-cut quadratic exchanges, and `sum_{r=4}^n (s_r / 2) C(n + 1, r + 1)` simple-permutation complementarity relations.
- **Universal quadratic-cubic reduction, non-homogeneous minimality, and quadraticity dichotomy** (`cubicRelIdeal_eq_relIdeal`, `sln_cubic_minimal_presentation`, `sln_minHomogGenCard`, `sln_definingRel_minimal`, `sln_isQuadratic_iff`, `sln_lowRank_presentations`): replaces `R_3` by quadratic alignment and recursive cubic relations against oscillating simple permutations without changing `|R_n|`, proves strict lower bound `|R| >= |R_n|` for every finite (even non-homogeneous) generating set `R` of the relation ideal in all characteristics, and proves that `H^*(n_n(K), K)` admits a minimal quadratic graded-commutative presentation if and only if `n <= 3`.

## Repository layout

- `Mathoverflow390465.lean` -- self-contained definitions and complete proofs of all 38 exported theorems.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/mathoverflow_390465.tex` and `paper/mathoverflow_390465.pdf` -- companion exposition with line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
