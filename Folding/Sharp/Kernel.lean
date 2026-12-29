import Sharp.Band

/-! A positive trigonometric kernel.  Its second chord moment is
10 / (n^2 + 2n + 2).  Both polynomial sums below telescope. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Sharp
variable {n N : ℕ}

def poly (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ range n, (a i : ℂ) * z^i

def energy (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℝ := ‖poly n a z‖^2

lemma expand (n : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    (energy n a z : ℂ) =
      ∑ i ∈ range n, ∑ j ∈ range n, ((a i : ℂ)*a j) * z^i * (conj z)^j := by
  rw [energy,← normSq_eq_norm_sq,← mul_conj,poly,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,map_mul,map_pow,conj_ofReal]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

lemma energy_band (n : ℕ) (a : ℕ → ℝ) : Band (n-1) (fun z => (energy n a z : ℂ)) := by
  simp only [expand]
  apply Band.sum (range n) (fun i z => ∑ j ∈ range n, ((a i:ℂ)*a j) * z^i * (conj z)^j)
  intro i hi
  apply Band.sum (range n) (fun j z => ((a i:ℂ)*a j) * z^i * (conj z)^j)
  intro j hj
  simp only [mem_range] at hi hj
  exact Band.atom (by omega) (by omega) _

lemma energy_sum (h : n ≤ N) (a : ℕ → ℝ) :
    (∑ k ∈ range N, energy n a (root N^k)) = (N:ℝ)*∑ i ∈ range n, (a i)^2 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum,ofReal_mul,ofReal_natCast,ofReal_sum]
  simp only [expand]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm]
  have hip := mem_range.mp hi
  have aux (j : ℕ) (hj : j ∈ range n) :
      (∑ k ∈ range N, ((a i:ℂ)*a j) * (root N^k)^i * (conj (root N^k))^j) =
        if i = j then ((a i:ℂ)*a j)*N else 0 := by
    simpa only [one_mul] using mono_sum (hip.trans_le h) ((mem_range.mp hj).trans_le h)
      ((a i:ℂ)*a j) (s := 1) (by simp)
  rw [sum_congr rfl aux]
  simp only [sum_ite_eq (s := range n),if_pos hi,ofReal_pow]
  ring

def coeff (n i : ℕ) : ℝ := ((i:ℝ)+1)*(n-i:ℝ)
def diff (n i : ℕ) : ℝ := (n:ℝ)-2*i
def total (n : ℕ) : ℝ := (n:ℝ)*(n+1)*(n+2)*(n^2+2*n+2)/30

lemma coeff_sum (n : ℕ) : (∑ k ∈ range n, coeff n k^2) = total n := by
  have aux (m : ℕ) : (∑ k ∈ range m, coeff n k^2) =
      (m:ℝ)*(m+1)*(2*m+1)*(3*m^2+3*m-1)/30 -
      (n+1)*(m:ℝ)^2*(m+1)^2/2 + (n+1)^2*(m:ℝ)*(m+1)*(2*m+1)/6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,coeff,Nat.cast_succ]
      ring
  rw [aux,total]
  ring

lemma diff_sum (n : ℕ) : (∑ k ∈ range (n+1), diff n k^2) = (n:ℝ)*(n+1)*(n+2)/3 := by
  have aux (m : ℕ) : (∑ k ∈ range m, diff n k^2) =
      (m:ℝ)*n^2-2*n*(m:ℝ)*(m-1)+2*(m:ℝ)*(m-1)*(2*m-1)/3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,diff,Nat.cast_succ]
      ring
  rw [aux,Nat.cast_add,Nat.cast_one]
  ring

lemma diff_poly (n : ℕ) (z : ℂ) :
    (1-z)*poly n (coeff n) z = poly (n+1) (diff n) z := by
  have h (k : ℕ) : (coeff n (k+1):ℂ) - (coeff n k:ℂ) = (diff n (k+1):ℂ) := by
    simp only [coeff,diff]
    push_cast
    ring
  have he : (∑ i ∈ range n, (coeff n i:ℂ)*z^i) =
      ∑ i ∈ range (n+1), (coeff n i:ℂ)*z^i := by
    rw [sum_range_succ]
    simp [coeff]
  rw [sub_mul,one_mul]
  unfold poly
  conv_lhs => lhs; rw [he,sum_range_succ']
  rw [Finset.mul_sum,sum_range_succ' (fun i => (diff n i:ℂ)*z^i)]
  have hz : coeff n 0 = diff n 0 := by simp [coeff,diff]
  rw [hz,add_sub_right_comm,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← h,pow_succ]
  ring

def K (n N : ℕ) (z : ℂ) : ℝ := energy n (coeff n) z / (N*total n)

lemma total_pos (hn : 0 < n) : 0 < total n := by unfold total; positivity

lemma K_nonneg (n N : ℕ) (z : ℂ) : 0 ≤ K n N z := by
  unfold K energy total
  positivity

lemma K_band (n N : ℕ) : Band (n-1) (fun z => (K n N z : ℂ)) := by
  simp only [K,div_eq_inv_mul,ofReal_mul]
  exact (energy_band n (coeff n)).mul_const _

lemma K_sum (hn : 0 < n) (h : n ≤ N) : (∑ k ∈ range N, K n N (root N^k)) = 1 := by
  unfold K
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,energy_sum h,coeff_sum,div_self]
  exact (mul_pos (by exact_mod_cast (hn.trans_le h) : (0:ℝ) < N) (total_pos hn)).ne'

lemma K_chord (hn : 0 < n) (h : n < N) :
    (∑ k ∈ range N, ‖root N^k - 1‖^2 * K n N (root N^k)) = 10 / ((n:ℝ)^2 + 2*n + 2) := by
  have hz (z : ℂ) : ‖z-1‖^2 * K n N z = energy (n+1) (diff n) z / (N*total n) := by
    rw [K,energy,energy,← diff_poly,norm_mul,mul_pow,norm_sub_rev z,mul_div_assoc]
  simp only [hz,div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,energy_sum (Nat.succ_le_of_lt h),diff_sum,total]
  have hN : 0 < N := hn.trans h
  field_simp
  ring

end Sharp
