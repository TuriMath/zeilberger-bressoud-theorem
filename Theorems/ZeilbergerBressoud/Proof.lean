import Mathlib
import Theorems.ZeilbergerBressoud.A
import Theorems.ZeilbergerBressoud.B
import Theorems.ZeilbergerBressoud.Equiv
import Theorems.ZeilbergerBressoud.Core
import Theorems.ZeilbergerBressoud.Laurent

/-!
# Zeilberger–Bressoud theorem (Andrews' q-Dyson conjecture): the proof

Károlyi–Nagy's proof (Proc. AMS 142 (2014), arXiv:1211.6484): multiply the Dyson product by
`∏ x_l^{A - a_l}` to get a polynomial; its top coefficient is given by Lagrange interpolation on
the grid `∏_l {1, q, …, q^{A - a_l}}` (Mathlib's Combinatorial Nullstellensatz plus a short
computation), all terms but one vanish, and the surviving term is the q-multinomial coefficient.
See `Grid.lean`, `Eval.lean`, `Lagrange.lean`, `Core.lean`, `Laurent.lean`.
-/

namespace TuriMath.ZeilbergerBressoud

open Polynomial

/-- Statement B (denominators cleared). -/
theorem main_B : B.Statement := by
  intro n _ a
  set K := RatFunc ℤ
  set f : ℤ[X] →+* K := algebraMap ℤ[X] K with hf
  have hinj : Function.Injective f := RatFunc.algebraMap_injective ℤ
  set q : K := f X with hq_def
  have hq0 : q ≠ 0 := by
    rw [hq_def]; intro h
    exact X_ne_zero (hinj (by simpa using h))
  have hq : ∀ m, 0 < m → q ^ m ≠ 1 := by
    intro m hm h
    have : f (X ^ m) = f 1 := by rw [map_pow, map_one]; exact h
    have h2 := hinj this
    have := congrArg natDegree h2
    simp at this
    omega
  have hqp : ∀ m, Eval.qp q m = f (B.qqPoch m) := by
    intro m
    simp [Eval.qp, B.qqPoch, map_prod, hq_def]
  have hcore := Core.coeff_dysonPoly q hq0 hq a
  have hmap : f ((Poly.dysonPoly (X : ℤ[X]) a).coeff
      (Finsupp.equivFunOnFinite.symm fun l => ∑ u, a u - a l)) =
      (Poly.dysonPoly q a).coeff (Finsupp.equivFunOnFinite.symm fun l => ∑ u, a u - a l) := by
    rw [← MvPolynomial.coeff_map, Poly.map_dysonPoly]
  rw [← Laurent.constantTerm_eq] at hmap
  rw [hcore] at hmap
  simp only [hqp] at hmap
  apply hinj
  rw [map_mul, map_prod, hmap]
  have : ∏ i, f (B.qqPoch (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [Ne, map_eq_zero_iff _ hinj]; exact B.qqPoch_ne_zero _
  field_simp

/-- **Zeilberger–Bressoud theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr main_B

end TuriMath.ZeilbergerBressoud
