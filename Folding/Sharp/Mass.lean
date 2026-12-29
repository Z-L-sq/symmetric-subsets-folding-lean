import Sharp.Peak

/-! Count the pairs that cross the boundary after a cyclic translation.
Select one of the possible sample offsets by averaging their masses. -/
noncomputable section
open Finset Complex Folding Set
open scoped ComplexConjugate
namespace Sharp
variable {n m r : ℕ} {a : Fin m → ℝ}

lemma cross_one (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (n : ℕ) (i : Fin m) :
    (∑ j ∈ range m, a i *
      K n (2*m) (conj (root (2*m)^i.val)*root (2*m)^(m+j))) ≤
    ∑ d ∈ range (2*m), if m ≤ i.val+d ∧ i.val+d < 2*m then K n (2*m) (root (2*m)^d) else 0 := by
  apply sum_push _ _ _ _ (fun j => m+j-i.val)
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ k _ g
    dsimp only at g
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have h : i.val+(m+j-i.val) = m+j := by omega
    have e : conj (root (2*m)^i.val)*root (2*m)^(m+j) = root (2*m)^(m+j-i.val) := by
      conv_lhs => arg 2; arg 2; rw [← h]
      rw [pow_add,← mul_assoc,mul_comm (conj _),unit_conj (by simp [norm_pow]),one_mul]
    rw [e,if_pos (by omega)]
    exact mul_le_of_le_one_left (K_nonneg _ _ _) (ha i).2
  · intro d _
    split
    · exact K_nonneg _ _ _
    · exact le_rfl

lemma cross_count (m d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ i : Fin m, if m ≤ i.val+d ∧ i.val+d < 2*m then c else 0) ≤ gap (2*m) d * c := by
  rw [← Finset.sum_filter]
  let e := fun i : Fin m => if d ≤ m then m-1-i.val else i.val
  calc
    _ ≤ ∑ _k ∈ range (min d (2*m-d)), c := by
      apply sum_push _ _ _ _ e
      · intro i hi
        have h := (mem_filter.mp hi).2
        rw [Finset.mem_range]
        unfold e
        split <;> omega
      · intro i _ j _ he
        apply Fin.ext
        unfold e at he
        split at he <;> omega
      · exact fun _ _ => le_rfl
      · exact fun _ _ => hc
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,gap]

lemma leakage (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hn : 4 ≤ n) (h : 2*n+1 ≤ 2*m) :
    (∑ j ∈ range m, blend n a (root (2*m)^(m+j))) ≤ ((2*m:ℕ):ℝ) / (2*n) := by
  unfold blend
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) (fun i _ => cross_one ha n i))
  rw [sum_comm]
  apply le_trans _ (K_displacement hn h)
  exact sum_le_sum (fun d _ => cross_count m d _ (K_nonneg _ _ _))

lemma retained (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (he : (∑ i, a i) = (m:ℝ)/2)
    (hn : 4 ≤ n) (h : 2*n+1 ≤ 2*m) :
    (m:ℝ)/2 - (m:ℝ)/n ≤ ∑ j ∈ range m, blend n a (root (2*m)^j) := by
  have g := blend_total (n := n) (by omega) (by omega) he
  have e : (∑ j ∈ range (2*m), blend n a (root (2*m)^j)) =
      (∑ j ∈ range m, blend n a (root (2*m)^j)) +
        ∑ j ∈ range m, blend n a (root (2*m)^(m+j)) := by
    convert sum_range_add (fun j => blend n a (root (2*m)^j)) m m using 2
    rw [two_mul m]
  rw [e] at g
  have l := leakage ha hn h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at l
  linarith

lemma blocks (f : ℕ → ℝ) (n r : ℕ) :
    (∑ k ∈ range (n*r), f k) = ∑ t ∈ range r, ∑ i ∈ range n, f (t+r*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [sum_range_succ (fun i => f (_+r*i)) n,sum_add_distrib]
    simp only [mul_comm r n,add_comm (n*r)]

lemma sample_upper (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (he : (∑ i, a i) = (m:ℝ)/2)
    (hn : 0 < n) (h : n ≤ 2*m) {s : ℂ} (hs : ‖s‖ = 1) :
    (∑ i, sample n a s i) ≤ (n:ℝ)/2 := by
  calc
    _ ≤ ∑ i ∈ range (2*n), blend n a (s * root (2*n)^i) := by
      apply sum_push _ _ _ _ Fin.val (fun _ _ => mem_range.mpr (by omega))
      · exact Fin.val_injective.injOn
      · exact fun _ _ => le_rfl
      · exact fun _ _ => blend_nn ha n _
    _ = _ := by
      rw [blend_sum hn h (by omega) he hs]
      push_cast
      ring

lemma select_offset (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (he : (∑ i, a i) = (m:ℝ)/2)
    (hn : 4 ≤ n) (hr : 2 ≤ r) (hm : m = n*r) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ (n:ℝ)/2 - 1 ≤ ∑ i, sample n a s i := by
  have hpos : 0 < n := by omega
  have hr' : 0 < r := by omega
  have h : 2*n+1 ≤ 2*m := by
    have g := Nat.mul_le_mul_left n hr
    omega
  have g := retained ha he hn h
  have eq : (∑ j ∈ range m, blend n a (root (2*m)^j)) =
      ∑ t ∈ range r, ∑ i, sample n a (root (2*m)^t) i := by
    have hrp : root (2*m)^r = root (2*n) := by
      rw [hm,← mul_assoc,root_stride _ hr']
    calc
      _ = ∑ t ∈ range r, ∑ i ∈ range n, blend n a (root (2*m)^(t+r*i)) := by
        conv_lhs => arg 1; rw [hm]
        apply blocks
      _ = _ := by
        apply sum_congr rfl
        intro t _
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [sample,pow_add,pow_mul,hrp]
  rw [eq,show (m:ℝ)/2 - (m:ℝ)/n = r*((n:ℝ)/2-1) by rw [hm,Nat.cast_mul];field_simp] at g
  by_contra! hf
  have lt := sum_lt_sum_of_nonempty (s := range r) (nonempty_range_iff.mpr hr'.ne')
    (fun t _ => hf (root (2*m)^t) (by simp [norm_pow]))
  rw [sum_const,card_range,nsmul_eq_mul] at lt
  exact (not_lt.mpr g) lt

end Sharp
