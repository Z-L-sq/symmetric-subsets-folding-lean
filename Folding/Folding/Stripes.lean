import Folding.Grid

/-! Deterministic approximation by stripes. An interval cutting any
stripe meets a full period contained in its enlargement by one period
on each side. Summing this observation proves the discrepancy estimate. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Folding

variable {ι : Type} [Fintype ι]

theorem sum_cross_left {T : ι → Set ℝ} (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (hm : ∀ i, MeasurableSet (T i)) (hf : ∀ i, volume (T i) < ∞)
    {B : Set ℝ} (hb : MeasurableSet B) (t : ℝ) :
    (∑ i, cross (T i) B t) = cross (⋃ i, T i) B t := by
  unfold cross common len
  rw [Set.iUnion_inter, measureReal_iUnion_fintype
    (fun i j h => (hd h).mono inter_subset_left inter_subset_left)
    (fun i => (hm i).inter (rev_meas hb _))
    (fun i => ((measure_mono inter_subset_left).trans_lt (hf i)).ne)]

theorem sum_cross_right {T : ι → Set ℝ} (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (hm : ∀ i, MeasurableSet (T i)) (hf : ∀ i, volume (T i) < ∞)
    {B : Set ℝ} (hb : MeasurableSet B) (t : ℝ) :
    (∑ i, cross B (T i) t) = cross B (⋃ i, T i) t := by
  rw [cross_symm hb (MeasurableSet.iUnion hm), ← sum_cross_left hd hm hf hb]
  exact Finset.sum_congr rfl fun i _ => cross_symm hb (hm i) t

theorem sum_cross_both {ι' : Type} [Fintype ι'] {T : ι → Set ℝ} {U : ι' → Set ℝ}
    (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (hm : ∀ i, MeasurableSet (T i)) (hf : ∀ i, volume (T i) < ∞)
    (gd : Pairwise fun i j => Disjoint (U i) (U j))
    (gm : ∀ i, MeasurableSet (U i)) (gf : ∀ i, volume (U i) < ∞) (t : ℝ) :
    (∑ i, ∑ j, cross (T i) (U j) t) = cross (⋃ i, T i) (⋃ j, U j) t := by
  simp_rw [fun i => sum_cross_right gd gm gf (hm i) t]
  exact sum_cross_left hd hm hf (MeasurableSet.iUnion gm) t

def bar (a q p : ℝ) (i : ℕ) := Ioo (a + (i:ℝ)*q) (a + i*q + q*p)
def stripes (a h p : ℝ) (m : ℕ) := ⋃ i : Fin m, bar a (h/m) p i.val

variable {a b h p q w : ℝ} {m : ℕ}

theorem bar_full (hp : p ≤ 1) (hq : 0 ≤ q) (a : ℝ) (i : ℕ) :
    bar a q p i ⊆ bar a q 1 i :=
  Ioo_subset_Ioo le_rfl (by linarith [mul_le_mul_of_nonneg_left hp hq])

theorem bar_in (h₁ : 0 ≤ h) (hp : p ≤ 1) (a : ℝ) (i : Fin m) :
    bar a (h/m) p i.val ⊆ Ioo a (a+h) := by
  have hn : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast (show i.val+1 ≤ m by omega)
  have hq : 0 ≤ h / m := div_nonneg h₁ hn.le
  have hg := mul_le_mul_of_nonneg_right hi hq
  have he : (m:ℝ) * (h/m) = h := by field_simp
  refine (bar_full hp hq a i.val).trans ?_
  exact Ioo_subset_Ioo (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem bars_apart (a : ℝ) (hq : 0 ≤ q) (hp : p ≤ 1) (m : ℕ) :
    Pairwise fun i j : Fin m => Disjoint (bar a q p i.val) (bar a q p j.val) := by
  have step {i j : Fin m} (hij : i < j) :
      Disjoint (bar a q p i.val) (bar a q p j.val) := by
    have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    have hh : a + (i.val:ℝ)*q + q*p ≤ a + j.val*q := by
      linarith [mul_le_mul_of_nonneg_right hi hq,mul_le_mul_of_nonneg_left hp hq]
    exact Set.disjoint_left.mpr fun _ x y => (not_lt_of_ge (x.2.le.trans hh)) y.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact step h
  · exact (step h).symm

theorem bar_len (a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (i : ℕ) :
    len (bar a q p i) = q*p := by
  unfold bar len
  rw [Real.volume_real_Ioo_of_le (le_add_of_nonneg_right (mul_nonneg hq hp))]
  ring

theorem stripes_sub (a : ℝ) (m : ℕ) (hh : 0 ≤ h) (hp : p ≤ 1) :
    stripes a h p m ⊆ Ioo a (a+h) := iUnion_subset (bar_in hh hp a)

theorem stripes_meas (a h p : ℝ) (m : ℕ) : MeasurableSet (stripes a h p m) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

theorem stripes_len (a : ℝ) (hm : 0 < m) (hh : 0 ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    len (stripes a h p m) = h*p := by
  have hq : 0 ≤ h / (m:ℝ) := by positivity
  unfold len stripes
  rw [measureReal_iUnion_fintype (bars_apart a hq hp' m) (fun _ => measurableSet_Ioo)
    (fun _ => measure_Ioo_lt_top.ne)]
  change (∑ i : Fin m, len (bar a (h/m) p i.val)) = _
  simp only [bar_len a hp hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0:ℝ)<m := by positivity
  field_simp

theorem bar_enlarge (a : ℝ) (i : ℕ) (hq : 0 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (u v : ℝ) :
    len (bar a q p i ∩ Ioo u v) ≤ p * len (bar a q 1 i ∩ Ioo (u-q) (v+q)) := by
  by_cases hi : (bar a q p i ∩ Ioo u v).Nonempty
  · obtain ⟨x,hx,h'⟩ := hi
    have hx' := bar_full hp' hq a i hx
    have sub : bar a q 1 i ⊆ Ioo (u-q) (v+q) := by
      intro y hy
      unfold bar at hx' hy
      rw [mem_Ioo] at hx' hy h'
      constructor <;> linarith
    rw [inter_eq_left.mpr sub, bar_len _ zero_le_one hq]
    refine (measureReal_mono inter_subset_left measure_Ioo_lt_top.ne).trans ?_
    change len (bar a q p i) ≤ _
    rw [bar_len a hp hq]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hi, len, measureReal_empty]
    exact mul_nonneg hp measureReal_nonneg

theorem stripes_interval (a : ℝ) (m : ℕ) (hh : 0 ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (u v : ℝ) : len (stripes a h p m ∩ Ioo u v) ≤
      p * len (Ioo a (a+h) ∩ Ioo u v) + 2*(h/m) := by
  let q := h / (m:ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  let E := Ioo (u-q) (v+q)
  have aux : len (stripes a h p m ∩ Ioo u v) ≤ p * len (stripes a h 1 m ∩ E) := by
    unfold len stripes
    rw [Set.iUnion_inter, Set.iUnion_inter]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    rw [measureReal_iUnion_fintype (fun i j hij =>
      (bars_apart a hq (le_refl 1) m hij).mono inter_subset_left inter_subset_left)
      (fun _ => measurableSet_Ioo.inter measurableSet_Ioo)
      (fun _ => ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bar_enlarge a i.val hq hp hp' u v
  have bound : len (Ioo a (a+h) ∩ E) ≤ len (Ioo a (a+h) ∩ Ioo u v) + 2*q := by
    unfold E len
    rw [Ioo_inter_Ioo,Ioo_inter_Ioo,Real.volume_real_Ioo,Real.volume_real_Ioo]
    have h₁ : min (a+h) (v+q) ≤ min (a+h) v + q := by
      rw [← sub_le_iff_le_add,le_min_iff]
      constructor <;> linarith [min_le_left (a+h) (v+q),min_le_right (a+h) (v+q)]
    have h₂ : max a u ≤ max a (u-q)+q := by
      rw [max_le_iff]
      constructor <;> linarith [le_max_left a (u-q),le_max_right a (u-q)]
    apply max_le
    · linarith [le_max_left (min (a+h) v - max a u) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (by positivity)
  have h₃ : len (stripes a h 1 m ∩ E) ≤ len (Ioo a (a+h) ∩ E) :=
    measureReal_mono (inter_subset_inter (stripes_sub a m hh (le_refl 1)) Set.Subset.rfl) ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
  refine aux.trans ((mul_le_mul_of_nonneg_left (h₃.trans bound) hp).trans ?_)
  change _ ≤ _ + 2*q
  linarith [mul_le_mul_of_nonneg_right hp' hq]

theorem cross_stripe_open (a : ℝ) (m : ℕ) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (u v t : ℝ) :
    cross (stripes a h p m) (Ioo u v) t ≤
    p * cross (Ioo a (a+h)) (Ioo u v) t + 2*(h/m) := by
  unfold cross common
  rw [rev_open]
  exact stripes_interval a m hh hp hp' _ _

end Folding
