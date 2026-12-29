import Folding.Stripes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod

/-! Fubini, partition of a Lebesgue measurable set, and an inequality
for any collection of cells whose sums fall in one window. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Folding

variable {S T : Set ℝ} {p : ℝ}

theorem borel_copy (hs : Legal S p) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Ico 0 1 ∧ len A = p ∧ peak A = peak S := by
  let A := toMeasurable volume S ∩ Ico 0 1
  have he : A =ᵐ[volume] S := by
    have h := ae_eq_set_inter hs.meas.toMeasurable_ae_eq
      (Ico_ae_eq_Icc (a := (0:ℝ)) (b := 1))
    rwa [inter_eq_self_of_subset_left hs.sub] at h
  exact ⟨A, (measurableSet_toMeasurable _ _).inter measurableSet_Ico, inter_subset_right,
    (measureReal_congr he).trans hs.mass, peak_ae he⟩

theorem slices (hs : MeasurableSet S) (ht : MeasurableSet T)
    (fs : volume S < ∞) (ft : volume T < ∞) :
    Integrable (cross S T) ∧ (∫ t, cross S T t) = len S * len T := by
  let μ : Measure ℝ := volume
  let R := (fun z : ℝ × ℝ => (z.2, z.1-z.2)) ⁻¹' (S ×ˢ T)
  have hp := measurePreserving_prod_sub_swap μ μ
  have hm : MeasurableSet R := hp.measurable (hs.prod ht)
  have hr : (μ.prod μ) R = μ S * μ T :=
    (hp.measure_preimage (hs.prod ht).nullMeasurableSet).trans (Measure.prod_prod _ _)
  have hf : (μ.prod μ) R ≠ ∞ := by
    rw [hr]
    exact ENNReal.mul_ne_top fs.ne ft.ne
  have hi : Integrable (R.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod μ) :=
    (integrableOn_const hf).integrable_indicator hm
  have he : (fun t => ∫ x, R.indicator (1 : ℝ × ℝ → ℝ) (t,x) ∂μ) = cross S T := by
    funext t
    have g : (fun x => R.indicator (1 : ℝ × ℝ → ℝ) (t,x)) =
        (common S T t).indicator (1 : ℝ → ℝ) := by
      funext x
      by_cases h : (t,x) ∈ R
      · rw [indicator_of_mem h, indicator_of_mem (show x ∈ common S T t from h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ common S T t from h)]
    rw [g]
    exact integral_indicator_one (hs.inter (rev_meas ht t))
  rw [← he]
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ t, ∫ x, R.indicator (1 : ℝ × ℝ → ℝ) (t,x) ∂μ ∂μ) = _
  rw [← integral_prod _ hi, integral_indicator_one hm, Measure.real, hr, ENNReal.toReal_mul]
  rfl

/-- Any selected rectangles whose coordinate sums land in W have
total area bounded by |W| times the largest score. -/
theorem window_mass {ι : Type} [Fintype ι] (A : ι → Set ℝ)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) < ∞)
    (hu : (⋃ i, A i) = S) (fs : volume S < ∞)
    (E : Finset (ι × ι)) {W : Set ℝ} (hw : MeasurableSet W) (fw : volume W < ∞)
    (he : ∀ z ∈ E, ∀ x ∈ A z.1, ∀ y ∈ A z.2, x + y ∈ W) :
    (∑ z ∈ E, len (A z.1) * len (A z.2)) ≤ len W * peak S := by
  let f := fun z : ι × ι => cross (A z.1) (A z.2)
  have hi (z : ι × ι) := slices (hm z.1) (hm z.2) (hf z.1) (hf z.2)
  have hs (z) (hz : z ∈ E) :
      (∫ t in W, f z t) = len (A z.1) * len (A z.2) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, (hi z).2]
    intro t ht
    apply cross_zero
    intro x hx hy
    exact ht (by simpa using he z hz x hx (t-x) hy)
  have hg : ∀ z ∈ E, Integrable (f z) (volume.restrict W) :=
    fun z _ => (hi z).1.integrableOn
  calc
    _ = ∑ z ∈ E, ∫ t in W, f z t := Finset.sum_congr rfl fun z hz => (hs z hz).symm
    _ = ∫ t in W, ∑ z ∈ E, f z t := (integral_finsetSum E hg).symm
    _ ≤ ∫ _ in W, peak S := by
      apply setIntegral_mono_on (integrable_finsetSum E hg) (integrableOn_const fw.ne) hw
      intro t _
      calc
        _ ≤ ∑ z, f z t := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ E) fun _ _ _ => measureReal_nonneg
        _ = score S t := by
          rw [Fintype.sum_prod_type]
          unfold f
          rw [sum_cross_both hd hm hf hd hm hf,hu]
          rfl
        _ ≤ _ := score_le_peak fs t
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

variable {n : ℕ} {h : ℝ}

def piece (S : Set ℝ) (h : ℝ) (i : Fin n) :=
  S ∩ Ico ((i.val:ℝ)*h) ((i.val:ℝ)*h+h)

theorem piece_union (hs : S ⊆ Ico 0 1) (hh : 0 < h) (full : n*h = 1) :
    (⋃ i : Fin n, piece S h i) = S := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro x hx
  have hl : 0 ≤ x/h := div_nonneg (hs hx).1 hh.le
  have hu : x/h < n := (div_lt_iff₀ hh).mpr (full ▸ (hs hx).2)
  refine mem_iUnion.mpr ⟨⟨⌊x/h⌋₊,(Nat.floor_lt hl).mpr hu⟩,hx,?_,?_⟩
  · exact (le_div_iff₀ hh).mp (Nat.floor_le hl)
  · simpa [add_mul] using (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))

theorem pieces_apart (S : Set ℝ) (hh : 0 ≤ h) :
    Pairwise fun i j : Fin n => Disjoint (piece S h i) (piece S h j) := by
  have step {i j : Fin n} (hij : i < j) :
      Disjoint (piece S h i) (piece S h j) := by
    have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (hy.2.1.trans' (show i.val*h+h ≤ j.val*h by
      simpa [add_mul] using mul_le_mul_of_nonneg_right e hh))) hx.2.2
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim step fun hji => (step hji).symm

def window (n k m : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => k ≤ z.1.val + z.2.val + 1 ∧ z.1.val + z.2.val + 1 < k+m

/-- Cell averages. Each group of m adjacent diagonals is supported
in a window of length (m+1)/n, even for very irregular sets. -/
theorem raw_exists (hs : Legal S p) (hn : 0 < n) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Icc (0:ℝ) 1) ∧ (∑ i, a i) = n*p ∧
      ∀ k m : ℕ, (∑ z ∈ window n k m, a z.1 * a z.2) ≤
        ((m:ℝ)+1)*n*peak S := by
  obtain ⟨A,ha,hu,hp,hq⟩ := borel_copy hs
  have fa : volume A < ∞ := (measure_mono hu).trans_lt measure_Ico_lt_top
  let h : ℝ := 1/n
  have hh : 0 < h := by unfold h; positivity
  have full : (n:ℝ)*h = 1 := by unfold h; field_simp
  let U := fun i : Fin n => piece A h i
  have hm (i) : MeasurableSet (U i) := ha.inter measurableSet_Ico
  have hf (i) : volume (U i) < ∞ := (measure_mono inter_subset_left).trans_lt fa
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := pieces_apart A hh.le
  have he : (⋃ i, U i) = A := piece_union hu hh full
  refine ⟨fun i => n*len (U i),fun i => ⟨mul_nonneg (by positivity) measureReal_nonneg,?_⟩,?_,?_⟩
  · have hb : len (U i) ≤ h := by
      apply (measureReal_mono inter_subset_right measure_Ico_lt_top.ne).trans
      rw [Real.volume_real_Ico_of_le (by linarith : (i.val:ℝ)*h ≤ i.val*h+h)]
      linarith
    exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ n)).trans full.le
  · rw [← Finset.mul_sum,← hp,← he]
    unfold len
    rw [measureReal_iUnion_fintype hd hm (fun i => (hf i).ne)]
  · intro k m
    let W := Icc (((k:ℝ)-1)*h) (((k:ℝ)+m)*h)
    have hw : len W = (m+1:ℝ)*h := by
      have g : (k:ℝ)-1 ≤ (k:ℝ)+m := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
      unfold W len
      rw [Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_right g hh.le)]
      ring
    have hz : ∀ z ∈ window n k m, ∀ x ∈ U z.1, ∀ y ∈ U z.2, x + y ∈ W := by
      intro z hzw x hx y hy
      obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hzw).2
      have l : (k:ℝ) ≤ z.1.val + (z.2.val:ℝ) + 1 := by exact_mod_cast hl
      have r : (z.1.val:ℝ) + z.2.val + 1 + 1 ≤ (k:ℝ) + m := by exact_mod_cast hr
      constructor
      · linarith [hx.2.1,hy.2.1,mul_le_mul_of_nonneg_right l hh.le]
      · linarith [hx.2.2,hy.2.2,mul_le_mul_of_nonneg_right r hh.le]
    have hb := window_mass U hd hm hf he fa (window n k m)
      (show MeasurableSet W from measurableSet_Icc) measure_Icc_lt_top hz
    rw [hw,hq] at hb
    calc
      _ = (n:ℝ)^2 * (∑ z ∈ window n k m, len (U z.1)*len (U z.2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (n:ℝ)^2 * ((m+1:ℝ)*h*peak S) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by nlinarith only [congrArg (fun x => ((m:ℝ)+1)*n*peak S * x) full]

end Folding
