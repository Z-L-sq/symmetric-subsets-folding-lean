import Sharp.Blend

/-! A whole diagonal is controlled, with no error.  The first identity
groups the original ordered pairs, and the second is finite quadrature. -/
noncomputable section
open Finset Complex Folding Set
open scoped ComplexConjugate
namespace Sharp
variable {n m : ℕ} {a : Fin m → ℝ} {B : ℝ}

lemma grouped (n : ℕ) (a : Fin m → ℝ) (z : ℂ) :
    (∑ i, a i * blend n a (conj (root (2*m)^i.val)*z)) =
      ∑ k ∈ range (2*m), diag a (k+1) * K n (2*m) (conj (root (2*m)^k) * z) := by
  unfold blend Folding.diag
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm (s := range (2*m))]
  refine sum_congr rfl (fun j _ => ?_)
  have h : i.val+j.val ∈ range (2*m) := mem_range.mpr (by omega)
  simp only [Nat.add_right_cancel_iff,ite_mul,zero_mul,sum_ite_eq,if_pos h,pow_add,map_mul]
  rw [mul_comm (conj (root (2*m)^i.val)) (conj (root (2*m)^j.val)),mul_assoc (conj (root (2*m)^j.val)),mul_assoc]

lemma blend_inner (hn : 0 < n) (h : n ≤ 2*m)
    (hb : ∀ k, diag a k ≤ m*B) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ i, a i * blend n a (conj (root (2*m)^i.val)*z)) ≤ m*B := by
  rw [grouped]
  calc
    _ ≤ ∑ k ∈ range (2*m), (m*B) * K n (2*m) (conj (root (2*m)^k) * z) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hb _) (K_nonneg _ _ _))
    _ = _ := by rw [← Finset.mul_sum,K_reverse hn h hz,mul_one]

lemma samples_eq (hn : 0 < n) (hm : n ≤ m) (a : Fin m → ℝ) {s : ℂ}
    (hs : ‖s‖ = 1) (t : ℂ) :
    ((2*m:ℕ):ℝ) * (∑ i ∈ range (2*n),
      blend n a (s*root (2*n)^i) * blend n a (t*conj (root (2*n)^i))) =
    ((2*n:ℕ):ℝ) * (∑ k ∈ range (2*m), K n (2*m) (root (2*m)^k) *
      ∑ j, a j * blend n a (conj (root (2*m)^j.val)*(t*s*conj (root (2*m)^k)))) := by
  conv_lhs => arg 2; arg 2; ext i; arg 1; unfold blend
  conv_rhs => arg 2; arg 2; ext i; rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [sum_comm, sum_comm (s := range (2*m)), Finset.mul_sum, Finset.mul_sum _ _ ((2*n:ℕ):ℝ)]
  refine sum_congr rfl ?_
  intro j _
  let p := conj (root (2*m)^j.val)
  have g := pair_quad (u := K n (2*m)) (v := blend n a) (K_band n (2*m))
    (blend_band n a) (N := 2*n) (M := 2*m) (by omega) (by omega) (s := p*s)
    (by simp [p,norm_pow,hs]) t
  calc
    _ = a j * (((2*m:ℕ):ℝ) * (∑ i ∈ range (2*n),
        K n (2*m) (p*s*root (2*n)^i) * blend n a (t * conj (root (2*n)^i)))) := by
      rw [mul_left_comm (a j),Finset.mul_sum _ _ (a j)]
      congr 1
      apply sum_congr rfl
      intro i _
      dsimp only [p]
      rw [mul_assoc,mul_assoc]
    _ = _ := by
      rw [g,mul_left_comm (a j),Finset.mul_sum _ _ (a j)]
      congr 1
      apply sum_congr rfl
      intro i _
      have e : t*(p*s)*conj (root (2*m)^i) = p*(t*s*conj (root (2*m)^i)) := by ring
      rw [e,mul_left_comm (a j)]

lemma samples_le (hn : 0 < n) (hm : n ≤ m) (hb : ∀ k, diag a k ≤ m*B)
    {s t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    (∑ i ∈ range (2*n),
      blend n a (s*root (2*n)^i) * blend n a (t*conj (root (2*n)^i))) ≤ n*B := by
  apply le_of_mul_le_mul_left _ (show 0 < ((2*m:ℕ):ℝ) by
    exact_mod_cast (show 0 < 2*m by omega))
  rw [samples_eq hn hm a hs]
  calc
    _ ≤ ((2*n:ℕ):ℝ) * (∑ k ∈ range (2*m), K n (2*m) (root (2*m)^k) * (m*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (blend_inner hn (by omega : n ≤ 2*m) hb
        (by simp [hs,ht,norm_pow])) (K_nonneg _ _ _)
    _ = _ := by
      rw [← sum_mul,K_sum hn (by omega)]
      push_cast
      ring

def sample (n : ℕ) (a : Fin m → ℝ) (s : ℂ) (i : Fin n) :=
  blend n a (s*root (2*n)^i.val)

lemma sample_diag (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hn : 0 < n) (hm : n ≤ m)
    (hb : ∀ k, diag a k ≤ m*B) {s : ℂ} (hs : ‖s‖ = 1) (k : ℕ) :
    diag (sample n a s) k ≤ n*B := by
  let t := s*root (2*n)^(k-1)
  have ht : ‖t‖ = 1 := by simp [t,norm_pow,hs]
  apply le_trans _ (samples_le hn hm hb hs ht)
  rw [diag_line]
  apply sum_push _ _ _ _ (fun z => z.1.val) (fun z _ => mem_range.mpr (by omega))
  · intro x hx y hy g
    have fx := (mem_filter.mp hx).2
    have fy := (mem_filter.mp hy).2
    exact Prod.ext (Fin.ext g) (Fin.ext (by dsimp only at g;omega))
  · intro z hz
    have f := (mem_filter.mp hz).2
    have e : t * conj (root (2*n)^z.1.val) = s * root (2*n)^z.2.val := by
      unfold t
      rw [show k-1 = z.2.val+z.1.val by omega,pow_add,← mul_assoc,mul_assoc,
        unit_conj (by simp [norm_pow]),mul_one]
    rw [e]
    exact le_rfl
  · exact fun _ _ => mul_nonneg (blend_nn ha n _) (blend_nn ha n _)

end Sharp
