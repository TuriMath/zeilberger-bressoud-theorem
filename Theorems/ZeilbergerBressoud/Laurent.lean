import Mathlib
import Theorems.ZeilbergerBressoud.B
import Theorems.ZeilbergerBressoud.Poly
import Theorems.ZeilbergerBressoud.Comb

/-!
# Zeilberger–Bressoud, proof: from Laurent polynomials to polynomials

Statement B's Dyson product `D` is the Laurent form of the polynomial `dysonPoly`:
`ι (dysonPoly X a) = x^{(A - a_l)_l} · D`, hence the constant term of `D` is the coefficient of
`∏ x_l^{A - a_l}` in `dysonPoly X a`.
-/

namespace TuriMath.ZeilbergerBressoud.Laurent

open Finset Polynomial

variable {n : ℕ}

/-- the embedding of polynomials in `x_1..x_n` over `ℤ[q]` into Laurent polynomials -/
noncomputable def ι (n : ℕ) : MvPolynomial (Fin n) ℤ[X] →ₐ[ℤ[X]] B.Laurent n :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (Pi.single i 1) 1

lemma ι_X (i : Fin n) : ι n (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  simp [ι]

lemma ι_C (c : ℤ[X]) : ι n (MvPolynomial.C c) = B.mono 0 c := by
  simp [ι, B.mono, AddMonoidAlgebra.coe_algebraMap]

lemma ι_term (i j : Fin n) (k : ℕ) :
    ι n (MvPolynomial.X j - MvPolynomial.C (X ^ k) * MvPolynomial.X i) =
      AddMonoidAlgebra.single (Pi.single j 1) 1 * (1 - B.mono (B.ratio i j) (X ^ k)) := by
  rw [map_sub, map_mul, ι_X, ι_C, ι_X, mul_sub, mul_one]
  congr 1
  simp only [B.mono, AddMonoidAlgebra.single_mul_single, zero_add, one_mul, mul_one, B.ratio]
  congr 1
  abel

lemma ι_term' (i j : Fin n) (k : ℕ) :
    ι n (MvPolynomial.X i - MvPolynomial.C (X ^ (k + 1)) * MvPolynomial.X j) =
      AddMonoidAlgebra.single (Pi.single i 1) 1 * (1 - B.mono (B.ratio j i) (X ^ (k + 1))) := by
  have := ι_term (n := n) j i (k + 1)
  exact this

lemma ι_block (i j : Fin n) (m : ℕ) :
    ι n (∏ k ∈ range m, (MvPolynomial.X j - MvPolynomial.C (X ^ k) * MvPolynomial.X i)) =
      AddMonoidAlgebra.single (m • (Pi.single j 1 : Fin n → ℤ)) 1 * B.pochLeft i j m := by
  rw [map_prod]
  simp only [ι_term]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_range, AddMonoidAlgebra.single_pow]
  simp [B.pochLeft]

lemma ι_block' (i j : Fin n) (m : ℕ) :
    ι n (∏ k ∈ range m, (MvPolynomial.X i - MvPolynomial.C (X ^ (k + 1)) * MvPolynomial.X j)) =
      AddMonoidAlgebra.single (m • (Pi.single i 1 : Fin n → ℤ)) 1 * B.pochRight i j m := by
  rw [map_prod]
  simp only [ι_term']
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_range, AddMonoidAlgebra.single_pow]
  simp [B.pochRight]

/-- the exponent vector `(A - a_l)_l` -/
def expVec (a : Fin n → ℕ) : Fin n → ℤ := fun l => ((∑ u, a u - a l : ℕ) : ℤ)

lemma ι_dyson (a : Fin n → ℕ) :
    ι n (Poly.dysonPoly (X : ℤ[X]) a) =
      AddMonoidAlgebra.single (expVec a) 1 * B.dysonProduct a := by
  have h : ∀ i j : Fin n,
      ι n ((∏ k ∈ range (a i), (MvPolynomial.X j - MvPolynomial.C (X ^ k) * MvPolynomial.X i)) *
        ∏ k ∈ range (a j), (MvPolynomial.X i - MvPolynomial.C (X ^ (k + 1)) * MvPolynomial.X j)) =
      AddMonoidAlgebra.single (a i • (Pi.single j 1 : Fin n → ℤ) + a j • Pi.single i 1) 1 *
        (B.pochLeft i j (a i) * B.pochRight i j (a j)) := by
    intro i j
    rw [map_mul, ι_block, ι_block']
    have : AddMonoidAlgebra.single (a i • (Pi.single j 1 : Fin n → ℤ) + a j • Pi.single i 1)
        (1 : ℤ[X]) = AddMonoidAlgebra.single (a i • (Pi.single j 1 : Fin n → ℤ)) 1 *
          AddMonoidAlgebra.single (a j • (Pi.single i 1 : Fin n → ℤ)) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [this]; ring
  unfold Poly.dysonPoly B.dysonProduct
  rw [map_prod]
  have h2 : ∀ i : Fin n, ι n (∏ j ∈ Ioi i, ((∏ k ∈ range (a i),
        (MvPolynomial.X j - MvPolynomial.C (X ^ k) * MvPolynomial.X i)) *
        ∏ k ∈ range (a j), (MvPolynomial.X i - MvPolynomial.C (X ^ (k + 1)) * MvPolynomial.X j))) =
      ∏ j ∈ Ioi i, (AddMonoidAlgebra.single (a i • (Pi.single j 1 : Fin n → ℤ) +
        a j • Pi.single i 1) 1 * (B.pochLeft i j (a i) * B.pochRight i j (a j))) := by
    intro i
    rw [map_prod]
    exact prod_congr rfl fun j _ => h i j
  rw [prod_congr rfl fun i _ => h2 i]
  simp only [Finset.prod_mul_distrib]
  congr 1
  simp only [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  funext l
  have hc := Comb.coord_sum a l
  have : ∀ i j : Fin n, (a i • (Pi.single j 1 : Fin n → ℤ) + a j • (Pi.single i 1 : Fin n → ℤ)) l =
      (((if j = l then a i else 0) + (if i = l then a j else 0) : ℕ) : ℤ) := by
    intro i j
    by_cases h1 : j = l <;> by_cases h2 : i = l <;> simp [h1, h2, Pi.single_apply]
  simp only [Finset.sum_apply, this, expVec]
  have e : ∑ i, ∑ j ∈ Ioi i, ((if j = l then a i else 0) + (if i = l then a j else 0)) =
      ∑ u, a u - a l := by omega
  rw [← e]
  push_cast
  rfl

lemma ι_monomial (μ : Fin n →₀ ℕ) (c : ℤ[X]) :
    ι n (MvPolynomial.monomial μ c) = AddMonoidAlgebra.single (fun i => (μ i : ℤ)) c := by
  unfold ι
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single]
  have : (algebraMap ℤ[X] (B.Laurent n)) c = AddMonoidAlgebra.single 0 c := by
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [this, AddMonoidAlgebra.single_mul_single]
  simp only [Finset.prod_const_one, one_pow, zero_add, mul_one]
  congr 1
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

lemma coeff_ι (P : MvPolynomial (Fin n) ℤ[X]) (ν : Fin n →₀ ℕ) :
    (ι n P).coeff (fun i => (ν i : ℤ)) = P.coeff ν := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [ι_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
    by_cases h : μ = ν
    · subst h; simp
    · have : (fun i => (μ i : ℤ)) ≠ fun i => (ν i : ℤ) := by
        intro h'
        apply h
        ext i
        exact_mod_cast congrFun h' i
      simp [Finsupp.single_apply, h, this]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_add, Finsupp.add_apply, hp, hq]

/-- the constant term of the Laurent Dyson product is a coefficient of the polynomial -/
theorem constantTerm_eq (a : Fin n → ℕ) :
    (B.dysonProduct a).coeff 0 =
      (Poly.dysonPoly (X : ℤ[X]) a).coeff
        (Finsupp.equivFunOnFinite.symm fun l => ∑ u, a u - a l) := by
  rw [← coeff_ι, ι_dyson, AddMonoidAlgebra.coeff_single_mul_apply]
  have : (fun i => ((Finsupp.equivFunOnFinite.symm fun l => ∑ u, a u - a l : Fin n →₀ ℕ) i : ℤ)) =
      expVec a := by
    funext l; simp [expVec]
  rw [this]
  simp

end TuriMath.ZeilbergerBressoud.Laurent
