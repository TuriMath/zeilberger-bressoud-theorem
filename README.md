# Zeilberger–Bressoud theorem (q-Dyson)

For `n ≥ 1` and non-negative integers `a_1, …, a_n`, the constant term (coefficient of `x_1^0 ⋯ x_n^0`) of the Laurent polynomial `∏_{1 ≤ i < j ≤ n} (x_i/x_j; q)_{a_i} (q x_j/x_i; q)_{a_j}` is `(q; q)_{a_1+⋯+a_n} / ((q; q)_{a_1} ⋯ (q; q)_{a_n})`, where `(a; q)_m = ∏_{k=0}^{m−1} (1 − a q^k)` is the q-Pochhammer symbol. In Lean the `x_i` are Laurent variables over `ℤ[q]`, and the equality is stated in `RatFunc ℤ` with the quotient taken there.

**Source:** Wikipedia, "Dyson conjecture" (q-Dyson section); D. Zeilberger and D. M. Bressoud, *Discrete Math.* 54 (1985) 201–224; proof follows G. Károlyi and Z. L. Nagy, *Proc. AMS* 142 (2014) 3007–3011, arXiv:1211.6484.
**Status:** verified, Tier 3.

## What is checked

`Theorems/ZeilbergerBressoud/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The Károlyi–Nagy Lagrange-interpolation proof. Mathlib has Alon's Combinatorial Nullstellensatz but not the coefficient formula, so `Lagrange.lean` derives it: the interpolant minus the polynomial vanishes on the grid, then the Nullstellensatz applies. `Grid.lean` shows that only one grid point avoids the zeros of the q-Dyson polynomial (a pigeonhole cover of `[0, A)` by intervals plus a maximal-inversion argument). In `Eval.lean` the Lagrange term at that point is computed by a division-free induction on `n`, telescoping q-Pochhammer ratios. `Laurent.lean` transports the Laurent constant term to a polynomial coefficient, and `main` follows from the cleared-denominator form via `Equiv`.

Main Mathlib lemmas: `MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`, `Polynomial.natDegree_prod_of_monic`, `Finset.prod_univ_sum`, `Finset.prod_range_add`, `AddMonoidAlgebra.prod_single`, `MvPolynomial.aeval_monomial`, `RatFunc.algebraMap_injective`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
