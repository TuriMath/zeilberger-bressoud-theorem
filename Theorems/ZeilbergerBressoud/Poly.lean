import Mathlib
import Theorems.ZeilbergerBressoud.Comb

/-!
# Zeilberger–Bressoud, proof: the q-Dyson polynomial

`dysonPoly q a = ∏_{i<j} ∏_{k<a_i} (x_j - q^k x_i) · ∏_{k<a_j} (x_i - q^{k+1} x_j)`
(the q-Dyson product multiplied by `∏_j x_j^{A - a_j}`), its total degree, and its mapping.
-/

namespace TuriMath.ZeilbergerBressoud.Poly

open Finset MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- the polynomial form of the q-Dyson product -/
noncomputable def dysonPoly (q : R) (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∏ i, ∏ j ∈ Ioi i, ((∏ k ∈ range (a i), (X j - C (q ^ k) * X i)) *
    ∏ k ∈ range (a j), (X i - C (q ^ (k + 1)) * X j))

lemma map_dysonPoly {S : Type*} [CommRing S] (f : R →+* S) (q : R) (a : Fin n → ℕ) :
    MvPolynomial.map f (dysonPoly q a) = dysonPoly (f q) a := by
  simp [dysonPoly, map_prod, map_pow]

lemma totalDegree_lin [Nontrivial R] (i j : Fin n) (c : R) : (X j - C c * X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_X j).le
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X i).le

lemma totalDegree_block [Nontrivial R] (i j : Fin n) (c : ℕ → R) (m : ℕ) :
    (∏ k ∈ range m, (X j - C (c k) * X i : MvPolynomial (Fin n) R)).totalDegree ≤ m := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ k ∈ range m, (X j - C (c k) * X i : MvPolynomial (Fin n) R).totalDegree
      ≤ ∑ k ∈ range m, 1 := sum_le_sum fun k _ => totalDegree_lin i j (c k)
    _ = m := by simp

lemma totalDegree_dysonPoly [Nontrivial R] (q : R) (a : Fin n → ℕ) :
    (dysonPoly q a).totalDegree ≤ ∑ l, (∑ u, a u - a l) := by
  unfold dysonPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  have key : ∑ i, ∑ j ∈ Ioi i, (a i + a j) = ∑ l, (∑ u, a u - a l) := by
    have hc : ∀ l, ∑ i, ∑ j ∈ Ioi i, ((if j = l then a i else 0) + (if i = l then a j else 0)) =
        ∑ u, a u - a l := by
      intro l
      have := Comb.coord_sum a l
      omega
    simp_rw [← hc]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
    simp
  rw [← key]
  refine sum_le_sum fun i _ => ?_
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_block i j (fun k => q ^ k) (a i)
  have h2 := totalDegree_block j i (fun k => q ^ (k + 1)) (a j)
  omega

end TuriMath.ZeilbergerBressoud.Poly
