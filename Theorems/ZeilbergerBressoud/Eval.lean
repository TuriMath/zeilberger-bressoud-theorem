import Mathlib

/-!
# Zeilberger–Bressoud, proof: evaluating the Lagrange term at the grid point

For a sequence `a : ℕ → ℕ` with partial sums `s i = a 0 + ⋯ + a (i-1)`, the numerator
(the q-Dyson polynomial evaluated at `x_i = q^{s i}`) and the Lagrange denominator are related to
`(q;q)_{s n} / ∏ (q;q)_{a i}` by a division-free identity in any commutative ring.
-/

namespace TuriMath.ZeilbergerBressoud.Eval

open Finset

variable {R : Type*} [CommRing R]

/-- partial sums -/
def s (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ u ∈ range n, a u

/-- `(q;q)_m` -/
def qp (q : R) (m : ℕ) : R := ∏ k ∈ range m, (1 - q ^ (k + 1))

/-- `∏_{k<m} (1 - q^(r+k+1))` -/
def W (q : R) (r m : ℕ) : R := ∏ k ∈ range m, (1 - q ^ (r + k + 1))

lemma s_succ (a : ℕ → ℕ) (n : ℕ) : s a (n + 1) = s a n + a n := by
  simp [s, sum_range_succ]

lemma s_mono (a : ℕ → ℕ) {i n : ℕ} (h : i < n) : s a i + a i ≤ s a n := by
  rw [← s_succ]
  unfold s
  exact sum_le_sum_of_subset (range_subset_range.mpr h)

lemma qp_add (q : R) (r m : ℕ) : qp q (r + m) = qp q r * W q r m := by
  unfold qp W
  rw [prod_range_add]

lemma W_zero (q : R) (m : ℕ) : W q 0 m = qp q m := by
  unfold W qp; simp

lemma blocks (a : ℕ → ℕ) (g : ℕ → R) (n : ℕ) :
    ∏ i ∈ range n, ∏ k ∈ range (a i), g (s a i + k) = ∏ m ∈ range (s a n), g m := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [prod_range_succ, ih, s_succ, prod_range_add]

/-- numerator -/
def numE (q : R) (a : ℕ → ℕ) (n : ℕ) : R :=
  ∏ j ∈ range n, ∏ i ∈ range j,
    ((∏ k ∈ range (a i), (q ^ s a j - q ^ k * q ^ s a i)) *
      ∏ k ∈ range (a j), (q ^ s a i - q ^ (k + 1) * q ^ s a j))

/-- denominator -/
def denE (q : R) (a : ℕ → ℕ) (n : ℕ) : R :=
  ∏ i ∈ range n, ((∏ k ∈ range (s a i), (q ^ s a i - q ^ k)) *
    ∏ k ∈ range (s a n - s a i - a i), (q ^ s a i - q ^ (s a i + 1 + k)))

lemma prod_sub_pow (q : R) (c m : ℕ) (e : ℕ → ℕ) :
    ∏ k ∈ range m, (q ^ c - q ^ (c + e k)) = q ^ (c * m) * ∏ k ∈ range m, (1 - q ^ (e k)) := by
  have : q ^ (c * m) = ∏ k ∈ range m, q ^ c := by
    rw [prod_const, card_range, pow_mul]
  rw [this, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [pow_add]; ring

lemma shift_term (q : R) (c m r : ℕ) :
    q ^ (c * m) * W q r m = ∏ k ∈ range m, (q ^ c - q ^ (c + (r + k + 1))) := by
  rw [prod_sub_pow q c m (fun k => r + k + 1)]; rfl

theorem eval_identity (q : R) (a : ℕ → ℕ) (n : ℕ) :
    numE q a n * ∏ i ∈ range n, qp q (a i) = qp q (s a n) * denE q a n := by
  induction n with
  | zero => simp [numE, denE, qp, s]
  | succ n ih =>
    set X1 : R := ∏ i ∈ range n, ∏ k ∈ range (a i), (q ^ s a n - q ^ k * q ^ s a i) with hX1
    set X2 : R := ∏ i ∈ range n, ∏ k ∈ range (a n), (q ^ s a i - q ^ (k + 1) * q ^ s a n)
      with hX2
    set E : R := ∏ i ∈ range n, ∏ k ∈ range (a n),
      (q ^ s a i - q ^ (s a i + 1 + ((s a n - s a i - a i) + k))) with hE
    set Dn : R := ∏ k ∈ range (s a n), (q ^ s a n - q ^ k) with hDn
    have hnum : numE q a (n + 1) = numE q a n * (X1 * X2) := by
      unfold numE
      rw [prod_range_succ, prod_mul_distrib]
    have hX1' : X1 = Dn := by
      rw [hX1, hDn, ← blocks a (fun m => q ^ s a n - q ^ m) n]
      refine prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_
      rw [pow_add, mul_comm]
    have hden : denE q a (n + 1) = denE q a n * E * Dn := by
      unfold denE
      rw [prod_range_succ, s_succ]
      have : ∀ i ∈ range n,
          ((∏ k ∈ range (s a i), (q ^ s a i - q ^ k)) *
            ∏ k ∈ range (s a n + a n - s a i - a i), (q ^ s a i - q ^ (s a i + 1 + k))) =
          ((∏ k ∈ range (s a i), (q ^ s a i - q ^ k)) *
            ∏ k ∈ range (s a n - s a i - a i), (q ^ s a i - q ^ (s a i + 1 + k))) *
          ∏ k ∈ range (a n),
            (q ^ s a i - q ^ (s a i + 1 + ((s a n - s a i - a i) + k))) := by
        intro i hi
        have h := s_mono a (mem_range.mp hi)
        have e : s a n + a n - s a i - a i = (s a n - s a i - a i) + a n := by omega
        rw [e, prod_range_add]; ring
      rw [prod_congr rfl this, prod_mul_distrib]
      simp [hE, hDn]
    have hXE : qp q (s a n) * X2 * qp q (a n) = qp q (s a n + a n) * E := by
      have hX2' : X2 = ∏ i ∈ range n, (q ^ (s a i * a n) * W q (s a n - s a i) (a n)) := by
        rw [hX2]
        refine prod_congr rfl fun i hi => ?_
        have h := s_mono a (mem_range.mp hi)
        refine Eq.trans ?_ (shift_term q (s a i) (a n) (s a n - s a i)).symm
        refine prod_congr rfl fun k _ => ?_
        have : s a n = s a i + (s a n - s a i) := by omega
        conv_lhs => rw [this, ← pow_add]
        congr 2; ring
      have hE' : E = ∏ i ∈ range n, (q ^ (s a i * a n) * W q (s a n - s a i - a i) (a n)) := by
        rw [hE]
        refine prod_congr rfl fun i hi => ?_
        refine Eq.trans ?_ (shift_term q (s a i) (a n) (s a n - s a i - a i)).symm
        refine prod_congr rfl fun k _ => ?_
        congr 2; ring
      -- telescoping
      have tele : (∏ i ∈ range n, W q (s a n - s a i) (a n)) * W q (s a n - s a n) (a n) =
          W q (s a n - s a 0) (a n) * ∏ i ∈ range n, W q (s a n - s a (i + 1)) (a n) := by
        have := prod_range_succ (fun i => W q (s a n - s a i) (a n)) n
        have h2 := prod_range_succ' (fun i => W q (s a n - s a i) (a n)) n
        rw [← this, h2]; ring
      have hρ : ∀ i ∈ range n, s a n - s a (i + 1) = s a n - s a i - a i := by
        intro i _; rw [s_succ]; omega
      have hprodW : ∏ i ∈ range n, W q (s a n - s a (i + 1)) (a n) =
          ∏ i ∈ range n, W q (s a n - s a i - a i) (a n) := prod_congr rfl (fun i hi => by rw [hρ i hi])
      rw [hX2', hE', prod_mul_distrib, prod_mul_distrib]
      have s0 : s a 0 = 0 := by simp [s]
      rw [Nat.sub_self, s0, Nat.sub_zero, W_zero, hprodW] at tele
      rw [qp_add q (s a n) (a n)]
      linear_combination (qp q (s a n) * ∏ x ∈ range n, q ^ (s a x * a n)) * tele
    rw [hnum, hden, hX1', prod_range_succ, s_succ]
    linear_combination (Dn * X2 * qp q (a n)) * ih + (denE q a n * Dn) * hXE

end TuriMath.ZeilbergerBressoud.Eval
