import Sharp.Moment
import Folding.Smooth

/-! Smooth a fine row, padded by zeros on the other half of the circle.
The height and total mass bounds are preserved. -/
noncomputable section
open Finset Complex Folding Set
open scoped ComplexConjugate
namespace Sharp

variable {m N n : ℕ} {a : Fin m → ℝ}

lemma K_conj (n N : ℕ) (z : ℂ) : K n N (conj z) = K n N z := by
  have e : poly n (coeff n) (conj z) = conj (poly n (coeff n) z) := by
    simp only [poly,map_sum,map_mul,map_pow,conj_ofReal]
  rw [K,K,energy,energy,e,norm_conj]

lemma K_points (hn : 0 < n) (hm : n ≤ m) (hN : n ≤ N) {z : ℂ} (hz : ‖z‖ = 1) :
    (m:ℝ) * ∑ k ∈ range N, K n m (z * root N^k) = N := by
  have h := real_quad (u := K n m) (K_band n m) (N := N) (M := m)
    (by omega) (by omega) hz
  rwa [K_sum hn hm,mul_one] at h

lemma K_reverse (hn : 0 < n) (hm : n ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k ∈ range m, K n m (conj (root m^k) * z)) = 1 := by
  have h := K_points hn hm hm (z := conj z) (by rwa [norm_conj])
  have e (k : ℕ) : K n m (conj z * root m^k) = K n m (conj (root m^k) * z) := by
    rw [← K_conj n m (conj z * root m^k),map_mul,starRingEnd_self_apply,mul_comm]
  simp only [e] at h
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast (hn.trans_le hm).ne')
  rwa [mul_one]

def blend (n : ℕ) (a : Fin m → ℝ) (z : ℂ) : ℝ :=
  ∑ j, a j * K n (2*m) (conj (root (2*m)^j.val) * z)

lemma blend_band (n : ℕ) (a : Fin m → ℝ) : Band (n-1) (fun z => (blend n a z:ℂ)) := by
  simp only [blend,ofReal_sum,ofReal_mul]
  apply Band.sum Finset.univ (fun (j : Fin m) z =>
    (a j:ℂ) * (K n (2*m) (conj (root (2*m)^j.val) * z):ℂ))
  intro j _
  exact ((K_band n (2*m)).rotate _).mul_const _

lemma blend_nn (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (n : ℕ) (z : ℂ) :
    0 ≤ blend n a z :=
  sum_nonneg (fun i _ => mul_nonneg (ha i).1 (K_nonneg _ _ _))

lemma blend_mem (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hn : 0 < n)
    (h : n ≤ 2*m) {z : ℂ} (hz : ‖z‖ = 1) : blend n a z ∈ Icc (0:ℝ) 1 := by
  refine ⟨blend_nn ha n _,?_⟩
  calc
    _ ≤ ∑ k ∈ range (2*m), K n (2*m) (conj (root (2*m)^k) * z) := by
      apply sum_push _ _ _ _ Fin.val (fun i _ => mem_range.mpr (by omega))
      · exact Fin.val_injective.injOn
      · intro i _
        exact mul_le_of_le_one_left (K_nonneg _ _ _) (ha i).2
      · exact fun _ _ => K_nonneg _ _ _
    _ = _ := K_reverse hn h hz

lemma blend_sum (hn : 0 < n) (h : n ≤ 2*m) (hN : n ≤ N)
    (he : (∑ i, a i) = (m:ℝ)/2) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k ∈ range N, blend n a (z * root N^k)) = (N:ℝ)/4 := by
  have hm : 0 < m := by omega
  apply mul_left_cancel₀ (show ((2*m:ℕ):ℝ) ≠ 0 by positivity)
  unfold blend
  rw [sum_comm,Finset.mul_sum]
  calc
    _ = ∑ i, a i * (N:ℝ) := by
      refine sum_congr rfl ?_
      intro i _
      simp only [← mul_assoc (conj (root (2*m)^i.val)) z,← Finset.mul_sum]
      rw [mul_left_comm, K_points hn h hN (by simp [norm_pow,hz])]
    _ = _ := by
      rw [← sum_mul,he]
      push_cast
      ring

lemma blend_total (hn : 0 < n) (h : n ≤ 2*m)
    (he : (∑ i, a i) = (m:ℝ)/2) :
    (∑ k ∈ range (2*m), blend n a (root (2*m)^k)) = (m:ℝ)/2 := by
  have h' := blend_sum hn h h he (z := 1) (by simp)
  simp only [one_mul] at h'
  rw [h']
  push_cast
  ring

end Sharp
