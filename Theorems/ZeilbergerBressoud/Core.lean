import Mathlib
import Theorems.ZeilbergerBressoud.Grid
import Theorems.ZeilbergerBressoud.Eval
import Theorems.ZeilbergerBressoud.Lagrange
import Theorems.ZeilbergerBressoud.Comb
import Theorems.ZeilbergerBressoud.Poly

/-!
# Zeilberger–Bressoud, proof: the coefficient over a field

Károlyi–Nagy's proof: the coefficient of `∏ x_l^{A - a_l}` in the q-Dyson polynomial is computed by
Lagrange interpolation on the grid `∏_l {1, q, …, q^{A - a_l}}`, where all terms but one vanish.
-/

namespace TuriMath.ZeilbergerBressoud.Core

open Finset MvPolynomial Classical
open _root_.TuriMath.ZeilbergerBressoud.Poly

variable {K : Type*} [Field K] {n : ℕ}

lemma pow_inj (q : K) (hq0 : q ≠ 0) (hq : ∀ m, 0 < m → q ^ m ≠ 1) {x y : ℕ}
    (h : q ^ x = q ^ y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply hq (y - x) (by omega)
    have e : q ^ x * q ^ (y - x) = q ^ x := by
      rw [← pow_add, show x + (y - x) = y by omega, ← h]
    exact (mul_eq_left₀ (pow_ne_zero _ hq0)).mp e
  · apply hq (x - y) (by omega)
    have e : q ^ y * q ^ (x - y) = q ^ y := by
      rw [← pow_add, show y + (x - y) = x by omega, h]
    exact (mul_eq_left₀ (pow_ne_zero _ hq0)).mp e

/-- evaluating the polynomial at a point of the form `x_l = q^(α l)` -/
lemma eval_dysonPoly (q : K) (a α : Fin n → ℕ) :
    MvPolynomial.eval (fun l => q ^ α l) (dysonPoly q a) =
      ∏ i, ∏ j ∈ Ioi i, ((∏ k ∈ range (a i), (q ^ α j - q ^ k * q ^ α i)) *
        ∏ k ∈ range (a j), (q ^ α i - q ^ (k + 1) * q ^ α j)) := by
  simp [dysonPoly, map_prod]

/-- a nonvanishing grid point is the identity point -/
lemma vanish_unless (q : K) (a α : Fin n → ℕ) (hb : ∀ i, α i + a i ≤ ∑ u, a u)
    (hne : MvPolynomial.eval (fun l => q ^ α l) (dysonPoly q a) ≠ 0) :
    ∀ i, α i = ∑ u ∈ Iio i, a u := by
  rw [eval_dysonPoly] at hne
  have hf : ∀ i j, i < j → (∏ k ∈ range (a i), (q ^ α j - q ^ k * q ^ α i)) ≠ 0 ∧
      (∏ k ∈ range (a j), (q ^ α i - q ^ (k + 1) * q ^ α j)) ≠ 0 := by
    intro i j hij
    have h1 := (Finset.prod_ne_zero_iff.mp hne) i (mem_univ _)
    have h2 := (Finset.prod_ne_zero_iff.mp h1) j (mem_Ioi.mpr hij)
    exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  apply Grid.alpha_eq a α hb
  · intro i j hij ⟨h1, h2⟩
    apply (hf i j hij).1
    apply Finset.prod_eq_zero (i := α j - α i) (mem_range.mpr (by omega))
    rw [← pow_add, show α j - α i + α i = α j by omega, sub_self]
  · intro i j hij ⟨h1, h2⟩
    apply (hf i j hij).2
    apply Finset.prod_eq_zero (i := α i - α j - 1) (mem_range.mpr (by omega))
    rw [← pow_add, show α i - α j - 1 + 1 + α j = α i by omega, sub_self]

lemma erase_split {M : Type*} [CommMonoid M] (f : ℕ → M) (c m : ℕ) :
    ∏ k ∈ (range (c + m + 1)).erase c, f k =
      (∏ k ∈ range c, f k) * ∏ k ∈ range m, f (c + 1 + k) := by
  induction m with
  | zero => simp [range_add_one, Finset.erase_insert]
  | succ m ih =>
    have e : range (c + (m + 1) + 1) = insert (c + m + 1) (range (c + m + 1)) := by
      rw [show c + (m + 1) + 1 = (c + m + 1) + 1 by omega]; exact range_add_one
    rw [e, Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), ih, prod_range_succ]
    rw [show c + 1 + m = c + m + 1 by omega]
    ac_rfl

/-- the value at the identity grid point. -/
lemma value_at_star (q : K) (hq0 : q ≠ 0) (hq : ∀ m, 0 < m → q ^ m ≠ 1) (a : Fin n → ℕ) :
    MvPolynomial.eval (fun l => q ^ (∑ u ∈ Iio l, a u)) (dysonPoly q a) *
      ∏ i, (∏ d ∈ ((range (∑ u, a u - a i + 1)).image (fun k => q ^ k)).erase
        (q ^ (∑ u ∈ Iio i, a u)), (q ^ (∑ u ∈ Iio i, a u) - d))⁻¹ =
      Eval.qp q (∑ u, a u) / ∏ i, Eval.qp q (a i) := by
  set ā : ℕ → ℕ := fun k => if h : k < n then a ⟨k, h⟩ else 0 with hā_def
  have hā : ∀ i : Fin n, ā i = a i := by intro i; simp [hā_def]
  have hs : ∀ i : Fin n, Eval.s ā i = ∑ u ∈ Iio i, a u := by
    intro i
    unfold Eval.s
    have := Finset.sum_map (Iio i) Fin.valEmbedding ā
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range] at this
    rw [this]
    exact sum_congr rfl fun u _ => hā u
  have hsn : Eval.s ā n = ∑ u, a u := by
    unfold Eval.s
    rw [← Fin.sum_univ_eq_sum_range ā n]
    exact sum_congr rfl fun u _ => hā u
  have hinj : Function.Injective (fun k : ℕ => q ^ k) := fun x y h => pow_inj q hq0 hq h
  have hnum : MvPolynomial.eval (fun l => q ^ (∑ u ∈ Iio l, a u)) (dysonPoly q a) =
      Eval.numE q ā n := by
    rw [eval_dysonPoly]
    have := Comb.prod_Ioi_eq_range (fun i j =>
      (∏ k ∈ range (ā i), (q ^ Eval.s ā j - q ^ k * q ^ Eval.s ā i)) *
        ∏ k ∈ range (ā j), (q ^ Eval.s ā i - q ^ (k + 1) * q ^ Eval.s ā j)) n
    unfold Eval.numE
    rw [← this]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [hā, hs]
  have hden : ∏ i, (∏ d ∈ ((range (∑ u, a u - a i + 1)).image (fun k => q ^ k)).erase
        (q ^ (∑ u ∈ Iio i, a u)), (q ^ (∑ u ∈ Iio i, a u) - d)) = Eval.denE q ā n := by
    unfold Eval.denE
    rw [← Fin.prod_univ_eq_prod_range (fun i => (∏ k ∈ range (Eval.s ā i),
      (q ^ Eval.s ā i - q ^ k)) * ∏ k ∈ range (Eval.s ā n - Eval.s ā i - ā i),
        (q ^ Eval.s ā i - q ^ (Eval.s ā i + 1 + k))) n]
    refine prod_congr rfl fun i _ => ?_
    have hsplit := Comb.sum_split a i
    have hle : ∑ u ∈ Iio i, a u ≤ ∑ u, a u - a i := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [← Finset.image_erase hinj, Finset.prod_image (fun x _ y _ h => hinj h)]
    rw [hs i, hsn, hā i, show ∑ u, a u - a i + 1 = ∑ u ∈ Iio i, a u + m + 1 by omega,
      erase_split (fun k => q ^ (∑ u ∈ Iio i, a u) - q ^ k),
      show ∑ u, a u - ∑ u ∈ Iio i, a u - a i = m by omega]
  have hden0 : Eval.denE q ā n ≠ 0 := by
    unfold Eval.denE
    refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
    · refine Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun h => ?_
      have := hinj h
      have := mem_range.mp hk
      omega
    · refine Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun h => ?_
      have := hinj h
      omega
  have hqp0 : ∀ m, Eval.qp q m ≠ 0 := by
    intro m
    unfold Eval.qp
    refine Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun h => hq (k + 1) (by omega) h.symm
  have hP : ∏ i, Eval.qp q (a i) = ∏ i ∈ range n, Eval.qp q (ā i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => Eval.qp q (ā i)) n]
    exact prod_congr rfl fun i _ => by rw [hā]
  have hP0 : ∏ i, Eval.qp q (a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hqp0 _
  have hid := Eval.eval_identity q ā n
  rw [hsn, ← hP] at hid
  rw [hnum, Finset.prod_inv_distrib, hden]
  field_simp
  linear_combination hid

/-- **The coefficient over a field** (Károlyi–Nagy). -/
theorem coeff_dysonPoly (q : K) (hq0 : q ≠ 0) (hq : ∀ m, 0 < m → q ^ m ≠ 1) (a : Fin n → ℕ) :
    (dysonPoly q a).coeff (Finsupp.equivFunOnFinite.symm fun l => ∑ u, a u - a l) =
      Eval.qp q (∑ u, a u) / ∏ i, Eval.qp q (a i) := by
  have hinj : Function.Injective (fun k : ℕ => q ^ k) := fun x y h => pow_inj q hq0 hq h
  set S : Fin n → Finset K := fun i => (range (∑ u, a u - a i + 1)).image (fun k => q ^ k) with hS
  have hcard : ∀ i, (S i).card = (∑ u, a u - a i) + 1 := by
    intro i; rw [hS]; simp only; rw [Finset.card_image_of_injective _ hinj, card_range]
  rw [Lagrange.coeff_formula (dysonPoly q a) S (fun l => ∑ u, a u - a l) hcard
    (totalDegree_dysonPoly q a)]
  rw [Finset.sum_eq_single (fun l => q ^ (∑ u ∈ Iio l, a u))]
  · exact value_at_star q hq0 hq a
  · intro c hc hne
    have hc' := Fintype.mem_piFinset.mp hc
    have : ∀ i, ∃ k, k ∈ range (∑ u, a u - a i + 1) ∧ q ^ k = c i := by
      intro i
      have := hc' i
      simp only [hS, mem_image] at this
      exact this
    choose α hα1 hα2 using this
    have hcα : c = fun l => q ^ α l := funext fun l => (hα2 l).symm
    have hb : ∀ i, α i + a i ≤ ∑ u, a u := by
      intro i; have := mem_range.mp (hα1 i)
      have : a i ≤ ∑ u, a u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    by_cases hz : MvPolynomial.eval c (dysonPoly q a) = 0
    · rw [hz, zero_mul]
    · exfalso
      apply hne
      rw [hcα]
      rw [hcα] at hz
      funext l
      rw [vanish_unless q a α hb hz l]
  · intro h
    exfalso; apply h
    rw [Fintype.mem_piFinset]
    intro i
    simp only [hS, mem_image, mem_range]
    refine ⟨∑ u ∈ Iio i, a u, ?_, rfl⟩
    have h2 : ∑ u ∈ Iio i, a u + a i + ∑ u ∈ Ioi i, a u = ∑ u, a u := Comb.sum_split a i
    omega

end TuriMath.ZeilbergerBressoud.Core
