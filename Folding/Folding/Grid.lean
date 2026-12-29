import Folding.Base

/-! A continuous folding problem has a *linear*, not a sampled, score between
adjacent knots for every equal-grid profile. This lemma also applies to
real heights between zero and one. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Folding

def cell (h : ℝ) (i : ℕ) := Ioo ((i:ℝ)*h) ((i:ℝ)*h+h)
def cross (S T : Set ℝ) (t : ℝ) := len (common S T t)

theorem cross_symm {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T) (t : ℝ) :
    cross S T t = cross T S t := by
  have e : common S T t = rev (common T S t) t := by
    ext x
    change (x ∈ S ∧ t-x ∈ T) ↔ (t-x ∈ T ∧ t-(t-x) ∈ S)
    rw [sub_sub_cancel, and_comm]
  unfold cross
  rw [e]
  exact rev_len (ht.inter (rev_meas hs _)).nullMeasurableSet _

theorem cross_sub {S T U V : Set ℝ} (hs : S ⊆ U) (ht : T ⊆ V) (hf : volume U < ∞) (t : ℝ) :
    cross S T t ≤ cross U V t := by
  apply measureReal_mono _ ((measure_mono inter_subset_left).trans_lt hf).ne
  exact fun _ hx => ⟨hs hx.1,ht hx.2⟩

theorem rev_open (a b t : ℝ) : rev (Ioo a b) t = Ioo (t-b) (t-a) := by
  ext x
  change (a < t-x ∧ t-x < b) ↔ t-b < x ∧ x < t-a
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

theorem cross_open (a b c d t : ℝ) :
    cross (Ioo a b) (Ioo c d) t = max (min b (t-c) - max a (t-d)) 0 := by
  unfold cross common len
  rw [rev_open,Ioo_inter_Ioo,Real.volume_real_Ioo]

theorem cross_zero {S T : Set ℝ} {t : ℝ} (hz : ∀ x ∈ S, t-x ∉ T) : cross S T t = 0 := by
  have g : common S T t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h => hz x h.1 h.2
  unfold cross len
  rw [g,measureReal_empty]

theorem cell_len {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : len (cell h i) = h := by
  unfold len cell
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

theorem cell_apart {h : ℝ} (hh : 0 ≤ h) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (cell h i) (cell h j) := by
  have aux {a b : ℕ} (hab : a < b) : Disjoint (cell h a) (cell h b) := by
    have p : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b from hab)
    have l : (a:ℝ)*h+h ≤ b*h := by linarith [mul_le_mul_of_nonneg_right p hh]
    exact Set.disjoint_left.mpr fun _ x y => (not_lt_of_ge (x.2.le.trans l)) y.1
  rcases lt_or_gt_of_ne hij with p|p
  · exact aux p
  · exact (aux p).symm

theorem cell_cross {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hs' : s ≤ h) (i j k : ℕ) :
    cross (cell h i) (cell h j) ((k:ℝ)*h+s) =
    (if i+j+1=k then h-s else 0) + (if i+j+1=k+1 then s else 0) := by
  unfold cell
  rw [cross_open]
  by_cases p : i+j+1=k
  · subst k
    simp only [if_true, Ne.symm (Nat.succ_ne_self _), if_false, add_zero]
    push_cast
    rw [min_eq_left (by linarith),max_eq_right (a := (i:ℝ)*h) (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [if_neg p]
  by_cases q : i+j+1=k+1
  · rw [if_pos q]
    have e : k=i+j := by omega
    subst k
    push_cast
    rw [min_eq_right (by linarith),max_eq_left (a := (i:ℝ)*h) (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [if_neg q,zero_add]
  apply max_eq_right
  rcases lt_or_gt_of_ne p with g|g
  · have e : (i:ℝ)+j+2 ≤ k := by exact_mod_cast (show i+j+2 ≤ k by omega)
    have w := mul_le_mul_of_nonneg_right e hh
    exact sub_nonpos.mpr ((min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _)))
  · have e : (k:ℝ)+1 ≤ (i:ℝ)+j := by exact_mod_cast (show k+1 ≤ i+j by omega)
    have w := mul_le_mul_of_nonneg_right e hh
    exact sub_nonpos.mpr ((min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _)))

def weighted {ι : Type} [Fintype ι] (T : ι → Set ℝ) (w : ι → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, (w i * w j) * cross (T i) (T j) t

def grid {n : ℕ} (h : ℝ) (w : Fin n → ℝ) (t : ℝ) :=
  weighted (fun i : Fin n => cell h i.val) w t

def diag {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, if i.val + j.val + 1 = k then w i * w j else 0

theorem grid_linear {n : ℕ} (w : Fin n → ℝ) {h s : ℝ}
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hs' : s ≤ h) (k : ℕ) :
    grid h w ((k:ℝ)*h+s) = (h-s) * diag w k + s * diag w (k+1) := by
  unfold grid weighted diag
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cell_cross hh hs hs']
  split_ifs <;> ring

theorem grid_le {n : ℕ} {w : Fin n → ℝ} {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b)
    (hc : ∀ k : ℕ, h * diag w k ≤ b) (t : ℝ) : grid h w t ≤ b := by
  by_cases ht : 0 ≤ t
  · let k := ⌊t/h⌋₊
    have t₁ : (k:ℝ)*h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
    have t₂ : t < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    let s := t - (k:ℝ)*h
    have hs : 0 ≤ s := by unfold s; linarith
    have hs' : s ≤ h := by unfold s; linarith
    calc
      grid h w t = grid h w ((k:ℝ)*h+s) := by rw [show (k:ℝ)*h+s = t by unfold s; ring]
      _ = (h-s)*diag w k + s*diag w (k+1) := grid_linear w hh.le hs hs' k
      _ ≤ b := by
        apply le_of_mul_le_mul_left _ hh
        linarith only [mul_le_mul_of_nonneg_left (hc k) (sub_nonneg.mpr hs'),
          mul_le_mul_of_nonneg_left (hc (k+1)) hs]
  · have no (i j : ℕ) : cross (cell h i) (cell h j) t = 0 := by
      apply cross_zero
      intro x h₁ h₂
      have e : 0 ≤ (i:ℝ)*h := by positivity
      have f : 0 ≤ (j:ℝ)*h := by positivity
      linarith [h₁.1,h₂.1]
    simpa only [grid,weighted,no,mul_zero,Finset.sum_const_zero] using hb

theorem score_union_le {ι : Type} [Fintype ι] (T : ι → Set ℝ) (t : ℝ) :
    score (⋃ i, T i) t ≤ ∑ i, ∑ j, cross (T i) (T j) t := by
  unfold score common rev len
  rw [Set.preimage_iUnion, Set.iUnion_inter]
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply Finset.sum_le_sum
  intro i _
  rw [Set.inter_iUnion]
  exact measureReal_iUnion_fintype_le _

end Folding
