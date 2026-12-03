import Mathlib

/-!
# Zeilberger–Bressoud, proof: small finite-sum lemmas over `Fin n`
-/

namespace TuriMath.ZeilbergerBressoud.Comb

open Finset

variable {n : ℕ}

lemma sum_split {M : Type*} [AddCommMonoid M] (f : Fin n → M) (l : Fin n) :
    ∑ u ∈ Iio l, f u + f l + ∑ u ∈ Ioi l, f u = ∑ u, f u := by
  have e1 : ∑ u ∈ Iio l, f u + ∑ u ∈ Ici l, f u = ∑ u, f u := by
    rw [← Finset.sum_union (by simp [Finset.disjoint_left])]
    congr 1; ext x; simp [lt_or_ge]
  have e2 : f l + ∑ u ∈ Ioi l, f u = ∑ u ∈ Ici l, f u := by
    rw [← Finset.insert_Ioi, Finset.sum_insert (by simp)]
  rw [add_assoc, e2, e1]

/-- coordinate `l` of the exponent vector `∑_{i<j} (a_i e_j + a_j e_i)` -/
lemma coord_sum (a : Fin n → ℕ) (l : Fin n) :
    ∑ i, ∑ j ∈ Ioi i, ((if j = l then a i else 0) + (if i = l then a j else 0)) + a l =
      ∑ u, a u := by
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j ∈ Ioi i, (if j = l then a i else 0) = ∑ u ∈ Iio l, a u := by
    have : ∀ i, ∑ j ∈ Ioi i, (if j = l then a i else 0) = if i < l then a i else 0 := by
      intro i
      rw [Finset.sum_ite_eq' (Ioi i) l (fun _ => a i)]
      simp
    simp only [this]
    rw [← Finset.sum_filter]
    congr 1; ext x; simp
  have h2 : ∑ i, ∑ j ∈ Ioi i, (if i = l then a j else 0) = ∑ u ∈ Ioi l, a u := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h1, h2, ← sum_split a l]
  ring

/-- reindex a pair product over `i < j` in `Fin n` as an iterated product over `range`. -/
lemma prod_Ioi_eq_range {M : Type*} [CommMonoid M] (g : ℕ → ℕ → M) (n : ℕ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, g i j = ∏ j ∈ range n, ∏ i ∈ range j, g i j := by
  rw [Finset.prod_comm' (t' := (univ : Finset (Fin n))) (s' := fun j => Iio j)
    (fun x y => by simp)]
  have : ∀ y : Fin n, ∏ x ∈ Iio y, g x y = ∏ i ∈ range (y : ℕ), g i y := by
    intro y
    have := Finset.prod_map (Iio y) Fin.valEmbedding (fun x => g x y)
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range] at this
    exact this.symm
  simp only [this]
  exact Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j, g i j) n

end TuriMath.ZeilbergerBressoud.Comb
