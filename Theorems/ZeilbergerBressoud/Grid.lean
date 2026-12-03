import Mathlib

/-!
# Zeilberger–Bressoud, proof: the combinatorial uniqueness lemma on the grid

If positions `α i` (with `α i + a i ≤ A = ∑ a`) avoid every zero of the q-Dyson polynomial
(`H1`, `H2` below, the conditions `α j ≠ α i + k` for `k < a i` and `α i ≠ α j + k + 1` for
`k < a j`, `i < j`), then `α i = ∑_{u < i} a u`.
-/

namespace TuriMath.ZeilbergerBressoud.Grid

open Finset

variable {n : ℕ}

lemma sum_le_of_subset {ι : Type*} (S : Finset ι) (a α : ι → ℕ) (lo hi : ℕ)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      Disjoint (Ico (α u) (α u + a u)) (Ico (α v) (α v + a v)))
    (hsub : ∀ u ∈ S, lo ≤ α u ∧ α u + a u ≤ hi) : ∑ u ∈ S, a u ≤ hi - lo := by
  have h1 : (S.biUnion fun u => Ico (α u) (α u + a u)).card = ∑ u ∈ S, a u := by
    rw [card_biUnion]
    · simp
    · intro u hu v hv huv
      exact hdisj u hu v hv huv
  have h2 : (S.biUnion fun u => Ico (α u) (α u + a u)) ⊆ Ico lo hi := by
    intro x hx
    simp only [mem_biUnion, mem_Ico] at hx ⊢
    obtain ⟨u, hu, h1, h2⟩ := hx
    have := hsub u hu
    omega
  have := card_le_card h2
  simp at this
  omega

theorem alpha_eq (a α : Fin n → ℕ)
    (hb : ∀ i, α i + a i ≤ ∑ u, a u)
    (H1 : ∀ i j, i < j → ¬(α i ≤ α j ∧ α j < α i + a i))
    (H2 : ∀ i j, i < j → ¬(α j < α i ∧ α i ≤ α j + a j)) :
    ∀ i, α i = ∑ u ∈ Iio i, a u := by
  set A := ∑ u, a u with hA
  have hdisj : ∀ u v : Fin n, u ≠ v →
      Disjoint (Ico (α u) (α u + a u)) (Ico (α v) (α v + a v)) := by
    have key : ∀ u v : Fin n, u < v →
        Disjoint (Ico (α u) (α u + a u)) (Ico (α v) (α v + a v)) := by
      intro u v huv
      have h1 := H1 u v huv
      have h2 := H2 u v huv
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_Ico] at hx hx'
      by_cases h : α u ≤ α v
      · apply h1; constructor <;> omega
      · apply h2; constructor <;> omega
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact key u v h
    · exact (key v u h).symm
  -- cover
  have cover : ∀ p < A, ∃ w, α w ≤ p ∧ p < α w + a w := by
    have h1 : (univ.biUnion fun u => Ico (α u) (α u + a u)).card = A := by
      rw [card_biUnion]
      · simp [hA]
      · intro u _ v _ huv
        exact hdisj u v huv
    have h2 : (univ.biUnion fun u => Ico (α u) (α u + a u)) ⊆ range A := by
      intro x hx
      simp only [mem_biUnion, mem_Ico, mem_range, mem_univ, true_and] at hx ⊢
      obtain ⟨u, h1, h2⟩ := hx
      have := hb u
      omega
    have h3 : (univ.biUnion fun u => Ico (α u) (α u + a u)) = range A :=
      eq_of_subset_of_card_le h2 (by simp [h1])
    intro p hp
    have : p ∈ range A := mem_range.mpr hp
    rw [← h3] at this
    simp only [mem_biUnion, mem_Ico, mem_univ, true_and] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw⟩
  -- no inversions
  have noinv : ∀ u v : Fin n, u < v → α u ≤ α v := by
    by_contra hcon
    push_neg at hcon
    let T : Finset (Fin n × Fin n) :=
      univ.filter (fun p => p.1 < p.2 ∧ α p.2 < α p.1)
    have hT : T.Nonempty := by
      obtain ⟨u, v, huv, h⟩ := hcon
      exact ⟨(u, v), by simp [T, huv, h]⟩
    obtain ⟨⟨u, v⟩, hmem, hmax⟩ := T.exists_max_image (fun p => (p.2 : ℕ)) hT
    simp only [T, mem_filter, mem_univ, true_and] at hmem hmax
    obtain ⟨huv, hlt⟩ := hmem
    have h2 := H2 u v huv
    have hgap : α v + a v < α u := by
      by_contra h; apply h2; constructor <;> omega
    have hpA : α v + a v < A := by have := hb u; omega
    obtain ⟨w, hw1, hw2⟩ := cover _ hpA
    have hvw : v < w := by
      rcases lt_trichotomy w v with h | h | h
      · exfalso
        have h1 := H1 w v h
        have h2 := H2 w v h
        by_cases hc : α v < α w
        · exact h2 ⟨hc, by omega⟩
        · exact h1 ⟨by omega, by omega⟩
      · subst h; omega
      · exact h
    have := hmax (u, w) (by simp only; exact ⟨huv.trans hvw, by omega⟩)
    simp only at this
    have : (v : ℕ) < w := hvw
    omega
  intro i
  have L : ∑ u ∈ Iio i, a u ≤ α i := by
    have := sum_le_of_subset (Iio i) a α 0 (α i)
      (fun u _ v _ huv => hdisj u v huv)
      (fun u hu => by
        have hu' : u < i := mem_Iio.mp hu
        have := noinv u i hu'
        have := H1 u i hu'
        constructor
        · omega
        · omega)
    simpa using this
  have R : ∑ u ∈ Ioi i, a u ≤ A - (α i + a i) := by
    apply sum_le_of_subset (Ioi i) a α (α i + a i) A
      (fun u _ v _ huv => hdisj u v huv)
    intro u hu
    have hu' : i < u := mem_Ioi.mp hu
    have := noinv i u hu'
    have := H1 i u hu'
    have := hb u
    constructor <;> omega
  have hsplit : ∑ u ∈ Iio i, a u + a i + ∑ u ∈ Ioi i, a u = A := by
    have e1 : ∑ u ∈ Iio i, a u + ∑ u ∈ Ici i, a u = A := by
      rw [hA, ← Finset.sum_union (by simp [Finset.disjoint_left])]
      congr 1; ext x; simp [lt_or_ge]
    have e2 : a i + ∑ u ∈ Ioi i, a u = ∑ u ∈ Ici i, a u := by
      rw [← Finset.Ioi_insert, Finset.sum_insert (by simp)]
    omega
  have := hb i
  omega

end TuriMath.ZeilbergerBressoud.Grid
