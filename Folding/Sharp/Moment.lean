import Sharp.Arc
import Sharp.Kernel

/-! The expected cyclic displacement under K is at most N / (2n).
The vanishing moment of order n+1 is what improves the constant here. -/
noncomputable section
open Finset Complex
open scoped Real ComplexConjugate
namespace Sharp

variable {n N r : ℕ}

lemma high_moment (hr : n ≤ r) (hN : n+r ≤ N) :
    (∑ k ∈ range N, (root N^k)^r * (K n N (root N^k):ℂ)) = 0 := by
  simp only [K,ofReal_div,← mul_div_assoc]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  suffices (∑ k ∈ range N, (root N^k)^r * (energy n (coeff n) (root N^k):ℂ)) = 0 by
    rw [this,zero_mul]
  simp only [expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp only [mem_range] at hi hj
  let c := (coeff n i:ℂ)*coeff n j
  calc
    _ = c * ∑ k ∈ range N, (root N^k)^(i+r) * (conj (root N^k))^j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      dsimp [c]
      rw [pow_add]
      ring
    _ = 0 := by
      rw [ortho (by omega : i+r < N) (by omega : j < N),if_neg (by omega),mul_zero]

lemma K_osc (hn : 0 < n) (hr : n ≤ r) (hN : n+r ≤ N) :
    (∑ k ∈ range N, ‖(root N^k)^r + 1‖^2 * K n N (root N^k)) = 2 := by
  have h := congrArg Complex.re (high_moment hr hN)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.zero_re] at h
  have hp (z : ℂ) (hz : ‖z‖ = 1) : ‖z+1‖^2 = 2+2*z.re := by
    rw [← normSq_eq_norm_sq,normSq_add,normSq_eq_norm_sq,hz,map_one,map_one,mul_one]
    ring
  have e (k : ℕ) : ‖(root N^k)^r+1‖^2 * K n N (root N^k) =
      2*K n N (root N^k) + 2*(((root N^k)^r).re*K n N (root N^k)) := by
    rw [hp _ (by simp [norm_pow])]
    ring
  simp only [e,sum_add_distrib,← Finset.mul_sum]
  rw [h,K_sum hn (by omega)]
  norm_num

def arc (N k : ℕ) : ℝ := ‖root N^k-1‖
def gap (N k : ℕ) : ℝ := (min k (N-k) : ℕ)

lemma gap_le {k : ℕ} (hN : 0 < N) (hk : k < N) :
    24 * gap N k ≤ N * (4*arc N k + (arc N k)^2) := by
  obtain ⟨a,⟨ha,hb⟩,he,hw,_⟩ := circle_angle hN hk.le
  apply le_of_mul_le_mul_left _ Real.pi_pos
  unfold gap arc
  rw [hw]
  linarith only [he,mul_le_mul_of_nonneg_left (arc_length ha hb) (Nat.cast_nonneg (α := ℝ) N)]

lemma K_second (hn : 0 < n) (h : n < N) :
    ((n:ℝ)+1)^2 * (∑ k ∈ range N, (arc N k)^2 * K n N (root N^k)) ≤ 10 := by
  unfold arc
  rw [K_chord hn h,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma K_first (hn : 4 ≤ n) (h : 2*n+1 ≤ N) :
    (∑ k ∈ range N, arc N k * K n N (root N^k)) ≤ 3/((n:ℝ)+1) := by
  have ho := K_osc (show 0 < n by omega) (show n ≤ n+1 by omega) (show n+(n+1) ≤ N by omega)
  have hg : (∑ k ∈ range N, ‖(root N^k)^(n+1) + 1‖^2 * K n N (root N^k)) ≤
      ∑ k ∈ range N, ((3/2)*((n:ℝ)+1)^2 * ((arc N k)^2 * K n N (root N^k)) -
        (9*((n:ℝ)+1)) * (arc N k * K n N (root N^k)) + 14*K n N (root N^k)) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨a,⟨ha,hb⟩,_,hw,hs⟩ := circle_angle (N := N) (by omega) (mem_range.mp hk).le
    have g := osc_est (r := ((n+1:ℕ):ℝ)) (by exact_mod_cast (show 5 ≤ n+1 by omega)) ha hb
    unfold arc
    rw [hw,hs]
    push_cast at g ⊢
    linarith only [mul_le_mul_of_nonneg_right g (K_nonneg n N (root N^k))]
  rw [ho,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    K_sum (by omega) (by omega)] at hg
  rw [le_div_iff₀ (by positivity)]
  linarith only [hg,K_second (n := n) (N := N) (by omega) (by omega)]

theorem K_displacement (hn : 4 ≤ n) (h : 2*n+1 ≤ N) :
    (∑ k ∈ range N, gap N k * K n N (root N^k)) ≤ (N:ℝ) / (2*n) := by
  have hp : 0 < n := by omega
  have h2 := K_second hp (show n < N by omega)
  have h2' : (∑ k ∈ range N, (arc N k)^2 * K n N (root N^k)) ≤ 10 / ((n:ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h2
  have ht : 4 * (3/((n:ℝ)+1)) + 10/((n:ℝ)+1)^2 ≤ 12/(n:ℝ) := by
    field_simp
    linarith
  have hb : 24 * (∑ k ∈ range N, gap N k * K n N (root N^k)) ≤
      N * (4 * (∑ k ∈ range N, arc N k * K n N (root N^k)) +
        (∑ k ∈ range N, (arc N k)^2 * K n N (root N^k))) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum ?_
    intro k hk
    linarith only [mul_le_mul_of_nonneg_right
      (gap_le (show 0 < N by omega) (mem_range.mp hk)) (K_nonneg n N (root N^k))]
  have H := hb.trans (mul_le_mul_of_nonneg_left ((add_le_add
    (mul_le_mul_of_nonneg_left (K_first hn h) (by norm_num : (0:ℝ) ≤ 4)) h2').trans ht)
      (Nat.cast_nonneg N))
  rw [show (N:ℝ)*(12/(n:ℝ)) = 24*((N:ℝ)/(2*n)) by field_simp;ring] at H
  linarith

end Sharp
