import Mathlib

/-!
# Zeilberger–Bressoud theorem (Andrews' q-Dyson conjecture): statement A

Formalizer A (Noether), from the source quote in TuriMath/zeilberger-bressoud-theorem#1.
-/

namespace TuriMath.ZeilbergerBressoud.A

open Polynomial

/-- The q-Pochhammer symbol `(a; q)_m = ∏_{k=0}^{m-1} (1 - a q^k)`, in any commutative ring.
For `m = 0` the product is empty, so `(a; q)_0 = 1`. -/
def qPochhammer {R : Type*} [CommRing R] (a q : R) (m : ℕ) : R :=
  ∏ k ∈ Finset.range m, (1 - a * q ^ k)

/-- Laurent polynomials in `x_1, …, x_n` with coefficients in `ℤ[q]`: the monoid algebra of the
exponent group `Fin n →₀ ℤ` over `ℤ[q]`. Exponents are integers, so every `x_i` is invertible. -/
abbrev Laurent (n : ℕ) : Type := AddMonoidAlgebra ℤ[X] (Fin n →₀ ℤ)

/-- The Laurent monomial `x_i / x_j` (exponent `+1` at `i`, `-1` at `j`, coefficient `1`). -/
noncomputable def ratio {n : ℕ} (i j : Fin n) : Laurent n :=
  AddMonoidAlgebra.single (Finsupp.single i 1 - Finsupp.single j 1) 1

/-- The scalar `q`, i.e. the polynomial variable `X ∈ ℤ[q]` placed at exponent `0`.
It is a coefficient, not a Laurent variable. -/
noncomputable def qL {n : ℕ} : Laurent n :=
  AddMonoidAlgebra.single 0 X

/-- The q-Dyson product
`∏_{1 ≤ i < j ≤ n} (x_i/x_j; q)_{a_i} (q x_j/x_i; q)_{a_j}`. -/
noncomputable def dysonProduct {n : ℕ} (a : Fin n → ℕ) : Laurent n :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    qPochhammer (ratio p.1 p.2) qL (a p.1) * qPochhammer (qL * ratio p.2 p.1) qL (a p.2)

/-- **Zeilberger–Bressoud theorem** (Andrews' q-Dyson conjecture).

Source → Lean, line by line:
* "n" (number of variables, n ≥ 1) → `n : ℕ`, `1 ≤ n`; indices `1..n` → `Fin n`.
* "a_1, …, a_n" (non-negative integers) → `a : Fin n → ℕ`.
* "x_1, …, x_n" (commuting, invertible indeterminates) → the Laurent ring `Laurent n`
  = `AddMonoidAlgebra ℤ[X] (Fin n →₀ ℤ)`; `x_i / x_j` → `ratio i j`.
* "q" (an indeterminate, a coefficient, not a Laurent variable) → `X : ℤ[X]`, embedded as `qL`.
* "(a; q)_n" (q-Pochhammer, ∏_{k=0}^{n-1} (1 - a q^k)) → `qPochhammer a q n`.
* "∏_{1 ≤ i < j ≤ n} (x_i/x_j; q)_{a_i} (q x_j/x_i; q)_{a_j}" → `dysonProduct a`
  (product over pairs `(i, j)` with `i < j`; the `q` shift is on the `x_j/x_i` factor).
* "the constant term of" → `(dysonProduct a).coeff 0`, the coefficient of `x_1^0 ⋯ x_n^0`,
  an element of `ℤ[q]`.
* "is (q; q)_{a_1+⋯+a_n} / ((q; q)_{a_1} ⋯ (q; q)_{a_n})" → equality in the field of rational
  functions `RatFunc ℤ`, i.e. both sides mapped from `ℤ[q]` by `algebraMap`, with the quotient
  taken there exactly as written (no clearing of denominators). -/
def Statement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → ℕ),
    algebraMap ℤ[X] (RatFunc ℤ) ((dysonProduct a).coeff 0) =
      algebraMap ℤ[X] (RatFunc ℤ) (qPochhammer X X (∑ i, a i)) /
        ∏ i, algebraMap ℤ[X] (RatFunc ℤ) (qPochhammer X X (a i))

/-! ## Sanity section

The hypotheses are `1 ≤ n` and `a : Fin n → ℕ`; they hold together, e.g. `n = 2`, `a = (1, 1)`. -/

example : ∃ (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → ℕ), n = 2 :=
  ⟨2, by norm_num, ![1, 1], rfl⟩

/-- The denominators are nonzero: `(q; q)_m ≠ 0` in `ℤ[q]` (each factor `1 - q^(k+1)` is a
nonzero polynomial), so the quotient on the right is a genuine quotient, not a junk `x / 0`. -/
example (m : ℕ) : qPochhammer (X : ℤ[X]) X m ≠ 0 := by
  unfold qPochhammer
  rw [Finset.prod_ne_zero_iff]
  intro k _ h
  have h1 := congrArg (Polynomial.eval 0) h
  simp at h1

/-- Edge case `n = 1`: no pairs, the product is `1`, and the right side is `(q;q)_{a}/(q;q)_{a}`. -/
example (a : Fin 1 → ℕ) : dysonProduct a = 1 := by
  unfold dysonProduct
  apply Finset.prod_eq_one
  intro p hp
  simp only [Finset.mem_filter] at hp
  exact absurd hp.2 (by have := Subsingleton.elim p.1 p.2; omega)

/-- Unfolding check on `qPochhammer`: `(a; q)_2 = (1 - a)(1 - a q)`. -/
example (a q : ℤ) : qPochhammer a q 2 = (1 - a) * (1 - a * q) := by
  simp [qPochhammer, Finset.prod_range_succ]

/-- Issue sanity check, `n = 2`, `a = (1, 1)`: the product is `(1 - x₁/x₂)(1 - q x₂/x₁)` and its
constant term is `1 + q`, which matches `(1-q)(1-q²)/((1-q)(1-q)) = 1 + q` on the right. -/
example : (dysonProduct (n := 2) ![1, 1]).coeff 0 = 1 + X := by
  have hpairs :
      (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by
    decide
  unfold dysonProduct
  rw [hpairs, Finset.prod_singleton]
  simp only [qPochhammer]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_range_one, pow_zero, mul_one]
  have hr : ratio (0 : Fin 2) 1 * ratio 1 0 = 1 := by
    unfold ratio
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    simp [AddMonoidAlgebra.one_def]
  have e : (1 - ratio (0 : Fin 2) 1) * (1 - qL * ratio 1 0)
      = 1 - ratio 0 1 - qL * ratio 1 0 + qL * (ratio 0 1 * ratio 1 0) := by ring
  rw [e, hr, mul_one]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, qL, ratio, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.one_def, zero_add]
  have h1 : (Finsupp.single (0 : Fin 2) (1 : ℤ) - Finsupp.single 1 1) ≠ 0 := by
    intro h; have := congrArg (· 0) h; simp at this
  have h2 : (Finsupp.single (1 : Fin 2) (1 : ℤ) - Finsupp.single 0 1) ≠ 0 := by
    intro h; have := congrArg (· 1) h; simp at this
  simp [Ne.symm h1, Ne.symm h2]

end TuriMath.ZeilbergerBressoud.A
