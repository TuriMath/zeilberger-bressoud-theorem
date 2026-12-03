import Mathlib
import Theorems.ZeilbergerBressoud.A
import Theorems.ZeilbergerBressoud.B

/-!
# Zeilberger–Bressoud: statements A and B are equivalent

Both formalizations use Laurent polynomials over `ℤ[q]`, but with exponent groups `Fin n →₀ ℤ`
(A) and `Fin n → ℤ` (B). We transport along the ring isomorphism induced by
`Finsupp.linearEquivFunOnFinite`, show it sends A's Dyson product to B's Dyson product and
preserves the constant term, then match the quotient forms (B's `statement_iff_ratFunc`).
Neither statement is proved here.
-/

namespace TuriMath.ZeilbergerBressoud

open Polynomial

/-- The additive equivalence of exponent groups. -/
noncomputable def expEquiv (n : ℕ) : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv

/-- The induced ring isomorphism of Laurent rings. -/
noncomputable def Φ (n : ℕ) : A.Laurent n ≃+* B.Laurent n :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ[X] (expEquiv n)

lemma Φ_single {n : ℕ} (e : Fin n →₀ ℤ) (c : ℤ[X]) :
    Φ n (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (⇑e) c := by
  simp only [Φ, AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

lemma Φ_ratio {n : ℕ} (i j : Fin n) : Φ n (A.ratio i j) = B.mono (B.ratio i j) 1 := by
  unfold A.ratio B.mono B.ratio
  rw [Φ_single]
  congr 1
  ext k
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma Φ_qL {n : ℕ} : Φ n (A.qL (n := n)) = B.mono 0 X := by
  unfold A.qL B.mono
  rw [Φ_single]; rfl

lemma mono_mul {n : ℕ} (e f : Fin n → ℤ) (c d : ℤ[X]) :
    B.mono e c * B.mono f d = B.mono (e + f) (c * d) := by
  simp [B.mono, AddMonoidAlgebra.single_mul_single]

lemma mono_pow {n : ℕ} (c : ℤ[X]) (k : ℕ) :
    (B.mono (0 : Fin n → ℤ) c) ^ k = B.mono 0 (c ^ k) := by
  induction k with
  | zero => simp [B.mono, AddMonoidAlgebra.one_def]
  | succ k ih => rw [pow_succ, ih, mono_mul]; simp [pow_succ]

lemma Φ_pochLeft {n : ℕ} (i j : Fin n) (m : ℕ) :
    Φ n (A.qPochhammer (A.ratio i j) A.qL m) = B.pochLeft i j m := by
  unfold A.qPochhammer B.pochLeft
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_one, map_mul, map_pow, Φ_ratio, Φ_qL, mono_pow, mono_mul]
  simp

lemma Φ_pochRight {n : ℕ} (i j : Fin n) (m : ℕ) :
    Φ n (A.qPochhammer (A.qL * A.ratio j i) A.qL m) = B.pochRight i j m := by
  unfold A.qPochhammer B.pochRight
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_one, map_mul, map_mul, map_pow, Φ_ratio, Φ_qL, mono_pow, mono_mul, mono_mul]
  simp [pow_succ, mul_comm]

lemma Φ_dyson {n : ℕ} (a : Fin n → ℕ) : Φ n (A.dysonProduct a) = B.dysonProduct a := by
  unfold A.dysonProduct B.dysonProduct
  rw [map_prod]
  have : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      Φ n (A.qPochhammer (A.ratio p.1 p.2) A.qL (a p.1) *
        A.qPochhammer (A.qL * A.ratio p.2 p.1) A.qL (a p.2)) =
      B.pochLeft p.1 p.2 (a p.1) * B.pochRight p.1 p.2 (a p.2) := by
    intro p _
    rw [map_mul, Φ_pochLeft, Φ_pochRight]
  rw [Finset.prod_congr rfl this]
  -- reindex the pair product as an iterated product over `i`, `j > i`
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

lemma Φ_coeff_zero {n : ℕ} (f : A.Laurent n) : (Φ n f).coeff 0 = f.coeff 0 := by
  unfold Φ
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  have : (0 : Fin n → ℤ) = expEquiv n 0 := by simp
  rw [this, Finsupp.equivMapDomain_apply]
  simp [expEquiv]

lemma qPoch_eq (m : ℕ) : A.qPochhammer (X : ℤ[X]) X m = B.qqPoch m := by
  unfold A.qPochhammer B.qqPoch
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_succ']

/-- **A ↔ B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  rw [B.statement_iff_ratFunc]
  unfold A.Statement B.StatementRatFunc
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun a => ?_
  rw [← Φ_dyson, Φ_coeff_zero]
  simp only [qPoch_eq]

end TuriMath.ZeilbergerBressoud
