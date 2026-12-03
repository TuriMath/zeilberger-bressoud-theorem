import Mathlib

/-!
# Zeilberger–Bressoud, proof: the Lagrange / Combinatorial Nullstellensatz coefficient formula

For `f ∈ K[x_1,…,x_n]` of total degree `≤ ∑ t_i` and finite sets `S_i ⊆ K` with `|S_i| = t_i + 1`,
the coefficient of `∏ x_i^{t_i}` in `f` is `∑_{c ∈ ∏ S_i} f(c) / ∏_i ∏_{d ∈ S_i \ {c_i}} (c_i - d)`.
Proved from Mathlib's Combinatorial Nullstellensatz (Alon's theorem 2).
-/

namespace TuriMath.ZeilbergerBressoud.Lagrange

open Finset Classical

variable {K : Type*} [Field K] {n : ℕ}

lemma natDegree_prod_X_sub (T : Finset K) :
    (∏ d ∈ T, (Polynomial.X - Polynomial.C d)).natDegree = T.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun d _ => Polynomial.monic_X_sub_C d]
  simp

/-- the univariate Lagrange basis polynomial of `c ∈ S` -/
noncomputable def lagPoly (S : Finset K) (c : K) : Polynomial K :=
  Polynomial.C ((∏ d ∈ S.erase c, (c - d))⁻¹) * ∏ d ∈ S.erase c, (Polynomial.X - Polynomial.C d)

lemma lagPoly_natDegree (S : Finset K) (c : K) (hc : c ∈ S) :
    (lagPoly S c).natDegree = S.card - 1 := by
  unfold lagPoly
  have hne : (∏ d ∈ S.erase c, (c - d))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
  rw [Polynomial.natDegree_C_mul hne, natDegree_prod_X_sub,
    Finset.card_erase_of_mem hc]

lemma lagPoly_coeff (S : Finset K) (c : K) (hc : c ∈ S) :
    (lagPoly S c).coeff (S.card - 1) = (∏ d ∈ S.erase c, (c - d))⁻¹ := by
  unfold lagPoly
  rw [Polynomial.coeff_C_mul]
  have : (S.card - 1) = (∏ d ∈ S.erase c, (Polynomial.X - Polynomial.C d)).natDegree := by
    rw [natDegree_prod_X_sub, Finset.card_erase_of_mem hc]
  rw [this, ← Polynomial.leadingCoeff]
  rw [(Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.monic_X_sub_C d).leadingCoeff]
  simp

lemma lagPoly_eval (S : Finset K) (c y : K) (hc : c ∈ S) (hy : y ∈ S) :
    (lagPoly S c).eval y = if y = c then 1 else 0 := by
  unfold lagPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with h
  · subst h
    have : ∏ d ∈ S.erase y, (y - d) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro d hd
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
    field_simp
  · rw [Finset.prod_eq_zero (i := y) (Finset.mem_erase.mpr ⟨h, hy⟩) (sub_self y)]
    simp

open MvPolynomial in
/-- Lagrange basis polynomial of a grid point -/
noncomputable def lagMv (S : Fin n → Finset K) (c : Fin n → K) : MvPolynomial (Fin n) K :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i) (lagPoly (S i) (c i))

lemma eval_aeval_X (y : Fin n → K) (i : Fin n) (p : Polynomial K) :
    MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (y i) := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval y) (MvPolynomial.X i) p
  rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at this
  exact this.symm

lemma eval_lagMv (S : Fin n → Finset K) (c y : Fin n → K)
    (hc : ∀ i, c i ∈ S i) (hy : ∀ i, y i ∈ S i) :
    MvPolynomial.eval y (lagMv S c) = if y = c then 1 else 0 := by
  unfold lagMv
  rw [map_prod]
  simp only [eval_aeval_X]
  simp only [fun i => lagPoly_eval (S i) (c i) (y i) (hc i) (hy i)]
  by_cases h : y = c
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma totalDegree_aeval_le (i : Fin n) (p : Polynomial K) (N : ℕ) (h : p.natDegree ≤ N) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) p).totalDegree ≤ N := by
  rw [Polynomial.aeval_eq_sum_range' (p := p) (n := N + 1) (by omega) (MvPolynomial.X i : MvPolynomial (Fin n) K)]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le (S := K) _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  have := Finset.mem_range.mp hk
  omega

lemma totalDegree_lagMv (S : Fin n → Finset K) (c : Fin n → K) (t : Fin n → ℕ)
    (h : ∀ i, (lagPoly (S i) (c i)).natDegree ≤ t i) :
    (lagMv S c).totalDegree ≤ ∑ i, t i := by
  unfold lagMv
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact totalDegree_aeval_le i _ _ (h i)

lemma prod_X_pow_eq (q : Fin n → ℕ) :
    ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (q i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm q) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
  · simp
  · simp

lemma coeff_prod_aeval (p : Fin n → Polynomial K) (t : Fin n → ℕ)
    (hp : ∀ i, (p i).natDegree ≤ t i) :
    (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) (p i)).coeff
      (Finsupp.equivFunOnFinite.symm t) = ∏ i, (p i).coeff (t i) := by
  have h1 : ∀ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) (p i) =
      ∑ k ∈ range (t i + 1), MvPolynomial.C ((p i).coeff k) * MvPolynomial.X i ^ k := by
    intro i
    rw [Polynomial.aeval_eq_sum_range' (p := p i) (n := t i + 1) (by have := hp i; omega)]
    simp [MvPolynomial.smul_eq_C_mul]
  simp only [h1]
  rw [Finset.prod_univ_sum]
  simp only [Finset.prod_mul_distrib, ← map_prod, prod_X_pow_eq]
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single t]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
  · intro q _ hq
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
    intro h
    exact hq (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h
    exfalso; apply h
    simp [Fintype.mem_piFinset]

/-- **Coefficient formula** (Lagrange interpolation / Combinatorial Nullstellensatz). -/
theorem coeff_formula (f : MvPolynomial (Fin n) K) (S : Fin n → Finset K) (t : Fin n → ℕ)
    (hS : ∀ i, (S i).card = t i + 1) (hdeg : f.totalDegree ≤ ∑ i, t i) :
    f.coeff (Finsupp.equivFunOnFinite.symm t) =
      ∑ c ∈ Fintype.piFinset S, MvPolynomial.eval c f *
        ∏ i, (∏ d ∈ (S i).erase (c i), (c i - d))⁻¹ := by
  set g : MvPolynomial (Fin n) K :=
    ∑ c ∈ Fintype.piFinset S, MvPolynomial.C (MvPolynomial.eval c f) * lagMv S c with hg
  have hnd : ∀ c ∈ Fintype.piFinset S, ∀ i, (lagPoly (S i) (c i)).natDegree = t i := by
    intro c hc i
    rw [lagPoly_natDegree _ _ (Fintype.mem_piFinset.mp hc i), hS i]; rfl
  have heval : ∀ y ∈ Fintype.piFinset S, MvPolynomial.eval y g = MvPolynomial.eval y f := by
    intro y hy
    rw [hg, map_sum, Finset.sum_eq_single y]
    · rw [map_mul, MvPolynomial.eval_C, eval_lagMv S y y (Fintype.mem_piFinset.mp hy)
        (Fintype.mem_piFinset.mp hy), if_pos rfl, mul_one]
    · intro c hc hcy
      rw [map_mul, MvPolynomial.eval_C, eval_lagMv S c y (Fintype.mem_piFinset.mp hc)
        (Fintype.mem_piFinset.mp hy), if_neg (Ne.symm hcy), mul_zero]
    · intro h; exact absurd hy h
  have hgdeg : g.totalDegree ≤ ∑ i, t i := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c hc => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_lagMv S c t fun i => (hnd c hc i).le
  have hgcoeff : g.coeff (Finsupp.equivFunOnFinite.symm t) =
      ∑ c ∈ Fintype.piFinset S, MvPolynomial.eval c f *
        ∏ i, (∏ d ∈ (S i).erase (c i), (c i - d))⁻¹ := by
    rw [hg, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [MvPolynomial.coeff_C_mul]
    congr 1
    unfold lagMv
    rw [coeff_prod_aeval _ t fun i => (hnd c hc i).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := lagPoly_coeff (S i) (c i) (Fintype.mem_piFinset.mp hc i)
    rw [hS i, Nat.add_sub_cancel] at this
    exact this
  rw [← hgcoeff]
  -- the difference vanishes on the grid and has small degree
  have hh : (f - g).coeff (Finsupp.equivFunOnFinite.symm t) = 0 := by
    by_contra hne
    have hdeg' : (f - g).totalDegree ≤ ∑ i, t i :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg hgdeg)
    have hle : (Finsupp.equivFunOnFinite.symm t).degree ≤ (f - g).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    have hdt : (Finsupp.equivFunOnFinite.symm t).degree = ∑ i, t i := by
      rw [Finsupp.degree_eq_sum]; simp
    obtain ⟨y, hy, hy'⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
      (f - g) (Finsupp.equivFunOnFinite.symm t) hne (by omega) S
      (fun i => by simp [hS i])
    apply hy'
    rw [map_sub, heval y (Fintype.mem_piFinset.mpr hy), sub_self]
  have := hh
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at this
  exact this

end TuriMath.ZeilbergerBressoud.Lagrange
