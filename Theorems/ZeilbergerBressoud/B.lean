import Mathlib

/-!
# Zeilberger–Bressoud theorem (Andrews' q-Dyson conjecture): statement B

Source (Wikipedia, "Dyson conjecture", § q-Dyson; proved by Zeilberger–Bressoud 1985):

> the constant term of ∏_{1 ≤ i < j ≤ n} (x_i/x_j; q)_{a_i} (q x_j/x_i; q)_{a_j}
> is (q; q)_{a_1+⋯+a_n} / ((q; q)_{a_1} ⋯ (q; q)_{a_n}),
> where (a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k) is the q-Pochhammer symbol.

## Mapping, source → Lean (one line each)
* "x_1, …, x_n" (invertible indeterminates) → the Laurent ring `Laurent n = ℤ[q][ℤⁿ]`,
  `AddMonoidAlgebra ℤ[X] (Fin n → ℤ)`; the monomial x^e (e ∈ ℤⁿ) with coefficient c is `mono e c`.
  Variables are indexed by `Fin n = {0, …, n-1}` instead of `{1, …, n}`.
* "q" (an ordinary variable, not a Laurent one) → `Polynomial.X` in the coefficient ring `ℤ[X]`.
* "x_i/x_j" → the monomial with exponent vector `ratio i j = eᵢ - eⱼ`.
* "(x_i/x_j; q)_{a_i}" = ∏_{k<a_i} (1 - (x_i/x_j) q^k) → `pochLeft i j (a i)`.
* "(q x_j/x_i; q)_{a_j}" = ∏_{k<a_j} (1 - (x_j/x_i) q^{k+1}) → `pochRight i j (a j)`.
* "∏_{1 ≤ i < j ≤ n}" → `∏ i, ∏ j ∈ Finset.Ioi i` (all pairs i < j in `Fin n`), see `dysonProduct`.
* "the constant term" (coefficient of x_1^0 ⋯ x_n^0, a polynomial in q) → `(dysonProduct a).coeff 0`.
* "(q; q)_m" = ∏_{k<m} (1 - q^{k+1}) → `qqPoch m : ℤ[X]`.
* "is (q;q)_{a_1+⋯+a_n} / ((q;q)_{a_1} ⋯ (q;q)_{a_n})" → stated with the denominator cleared:
  `CT * ∏ i, qqPoch (a i) = qqPoch (∑ i, a i)` in `ℤ[X]`. Every `qqPoch m ≠ 0` and `ℤ[X]` is a
  domain, so this is the same as the quotient equality; `statement_iff_ratFunc` below proves the
  equivalence with the literal quotient form in the field of rational functions `RatFunc ℤ`.
* "n" ≥ 1, "a_1, …, a_n" non-negative integers → `1 ≤ n`, `a : Fin n → ℕ`.
-/

namespace TuriMath.ZeilbergerBressoud.B

open Polynomial

/-- Laurent polynomials in `x_0, …, x_{n-1}` with coefficients in `ℤ[q]`. -/
abbrev Laurent (n : ℕ) := AddMonoidAlgebra ℤ[X] (Fin n → ℤ)

/-- The term `c · x^e`, where `x^e = ∏ x_i ^ (e i)` with integer exponents. -/
noncomputable def mono {n : ℕ} (e : Fin n → ℤ) (c : ℤ[X]) : Laurent n :=
  AddMonoidAlgebra.single e c

/-- Exponent vector of `x_i / x_j`. -/
def ratio {n : ℕ} (i j : Fin n) : Fin n → ℤ := Pi.single i 1 - Pi.single j 1

/-- `(x_i/x_j; q)_m = ∏_{k=0}^{m-1} (1 - (x_i/x_j) q^k)`. -/
noncomputable def pochLeft {n : ℕ} (i j : Fin n) (m : ℕ) : Laurent n :=
  ∏ k ∈ Finset.range m, (1 - mono (ratio i j) (X ^ k))

/-- `(q x_j/x_i; q)_m = ∏_{k=0}^{m-1} (1 - (x_j/x_i) q^(k+1))`. -/
noncomputable def pochRight {n : ℕ} (i j : Fin n) (m : ℕ) : Laurent n :=
  ∏ k ∈ Finset.range m, (1 - mono (ratio j i) (X ^ (k + 1)))

/-- `∏_{i<j} (x_i/x_j; q)_{a_i} (q x_j/x_i; q)_{a_j}`. -/
noncomputable def dysonProduct {n : ℕ} (a : Fin n → ℕ) : Laurent n :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (pochLeft i j (a i) * pochRight i j (a j))

/-- `(q; q)_m = ∏_{k=0}^{m-1} (1 - q^(k+1))`, a polynomial in `q`. -/
noncomputable def qqPoch (m : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.range m, (1 - X ^ (k + 1))

/-- **Zeilberger–Bressoud (q-Dyson).** For `n ≥ 1` and `a_1, …, a_n ≥ 0`, the constant term `CT`
of the q-Dyson product satisfies `CT · (q;q)_{a_1} ⋯ (q;q)_{a_n} = (q;q)_{a_1+⋯+a_n}`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℕ,
    (dysonProduct a).coeff 0 * ∏ i, qqPoch (a i) = qqPoch (∑ i, a i)

/-! ## Faithfulness: the cleared-denominator form is the quotient form -/

lemma qqPoch_ne_zero (m : ℕ) : qqPoch m ≠ 0 := by
  unfold qqPoch
  rw [Finset.prod_ne_zero_iff]
  intro k _ h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- The statement read literally, with the quotient taken in the field of rational functions
in `q`. -/
def StatementRatFunc : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℕ,
    (algebraMap ℤ[X] (RatFunc ℤ) ((dysonProduct a).coeff 0)) =
      algebraMap ℤ[X] (RatFunc ℤ) (qqPoch (∑ i, a i)) /
        ∏ i, algebraMap ℤ[X] (RatFunc ℤ) (qqPoch (a i))

lemma statement_iff_ratFunc : Statement ↔ StatementRatFunc := by
  have key : ∀ (c d N : ℤ[X]), d ≠ 0 →
      (c * d = N ↔ algebraMap ℤ[X] (RatFunc ℤ) c =
        algebraMap ℤ[X] (RatFunc ℤ) N / algebraMap ℤ[X] (RatFunc ℤ) d) := by
    intro c d N hd
    have hd' : algebraMap ℤ[X] (RatFunc ℤ) d ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℤ)]
    rw [eq_div_iff hd', ← map_mul, (RatFunc.algebraMap_injective ℤ).eq_iff]
  unfold Statement StatementRatFunc
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun a => ?_
  rw [← map_prod]
  exact key _ _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => qqPoch_ne_zero (a i))

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `n = 2`, `a = (1, 1)`. -/
example : ∃ n : ℕ, ∃ _ : Fin n → ℕ, 1 ≤ n := ⟨2, fun _ => 1, by norm_num⟩

/-- `n = 1`: there are no pairs `i < j`, the product is `1`, and both sides are `(q;q)_{a_1}`. -/
example (a : Fin 1 → ℕ) :
    (dysonProduct a).coeff 0 * ∏ i, qqPoch (a i) = qqPoch (∑ i, a i) := by
  have : dysonProduct a = 1 := by
    unfold dysonProduct
    refine Finset.prod_eq_one fun i _ => ?_
    have : Finset.Ioi i = ∅ := by
      ext j; simp [Fin.lt_def]
    simp [this]
  simp [this]

/-- `n = 2`, `a = (1, 1)`: the product is `(1 - x_0/x_1)(1 - q x_1/x_0)`
`= 1 - x_0/x_1 - q x_1/x_0 + q`, with constant term `1 + q`. -/
lemma ct_two_one_one : (dysonProduct (fun _ : Fin 2 => 1)).coeff 0 = 1 + X := by
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hp : dysonProduct (fun _ : Fin 2 => 1) =
      1 - mono (ratio 0 1) 1 - mono (ratio 1 0) X + mono 0 X := by
    simp only [dysonProduct, Fin.prod_univ_two, hI0, hI1, Finset.prod_singleton,
      Finset.prod_empty, mul_one, pochLeft, pochRight, Finset.prod_range_one, pow_zero, zero_add,
      pow_one]
    have : ratio (0 : Fin 2) 1 + ratio 1 0 = 0 := by
      unfold ratio; abel
    simp only [mono, sub_mul, mul_sub, one_mul, mul_one, AddMonoidAlgebra.single_mul_single, this]
    abel
  have h01 : ratio (0 : Fin 2) 1 ≠ 0 := fun h => by
    have := congrFun h 0; simp [ratio] at this
  have h10 : ratio (1 : Fin 2) 0 ≠ 0 := fun h => by
    have := congrFun h 0; simp [ratio] at this
  rw [hp]
  simp [mono, AddMonoidAlgebra.coeff_single, h01.symm, h10.symm]

/-- The whole statement at `n = 2`, `a = (1, 1)`: `(1 + q)(1 - q)(1 - q) = (1 - q)(1 - q²)`,
i.e. the right side `(q;q)_2 / ((q;q)_1 (q;q)_1) = 1 + q` matches the constant term. -/
example : (dysonProduct (fun _ : Fin 2 => 1)).coeff 0 * ∏ i, qqPoch ((fun _ : Fin 2 => 1) i) =
    qqPoch (∑ i, (fun _ : Fin 2 => 1) i) := by
  rw [ct_two_one_one]
  simp [qqPoch, Finset.prod_range_succ]
  ring

/-- A wrong right-hand side is rejected at `n = 2`, `a = (1, 1)`: the constant term is not `1`
(evaluate at `q = 1`: `1 + 1 ≠ 1`). So the statement has content. -/
example : (dysonProduct (fun _ : Fin 2 => 1)).coeff 0 ≠ 1 := by
  rw [ct_two_one_one]
  intro h
  have := congrArg (Polynomial.eval 1) h
  norm_num at this

end TuriMath.ZeilbergerBressoud.B
