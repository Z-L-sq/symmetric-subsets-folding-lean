import Folding.Slices
import Folding.Upper

/-! The area under the score and the elementary tent bound. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Folding

variable {S : Set ℝ} {p t : ℝ}

theorem Legal.peak_le (hs : Legal S p) : peak S ≤ p :=
  Folding.peak_le fun t => (score_le hs.fin t).trans hs.mass.le

theorem Legal.mass_le (hs : Legal S p) : p ≤ 1 := by
  rw [← hs.mass]
  simpa [len] using (measureReal_mono (μ := volume) hs.sub measure_Icc_lt_top.ne)

theorem Legal.area (hs : Legal S p) : Integrable (score S) ∧ (∫ t, score S t) = p^2 := by
  obtain ⟨A,_,h,he⟩ := hs.meas.exists_measurable_superset_ae_eq
  have hm := measure_congr he
  have hf : volume A < ∞ := hm.trans_lt hs.fin
  rw [← funext (score_ae he),← hs.mass,← (show len A = len S from measureReal_congr he), pow_two]
  exact slices h h hf hf

theorem Legal.center (hs : Legal S p) : 2*p-1 ≤ peak S := by
  have hi : rev S 1 ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    have h : 1-x ∈ Icc (0:ℝ) 1 := hs.sub hx
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have hu : len (S ∪ rev S 1) ≤ 1 := by
    simpa [len] using (measureReal_mono (μ := volume) (union_subset hs.sub hi) measure_Icc_lt_top.ne)
  have hr : NullMeasurableSet (rev S 1) volume :=
    hs.meas.preimage (volume.measurePreserving_sub_left 1).quasiMeasurePreserving
  have hb := measureReal_union_add_inter₀ hr hs.fin.ne
    ((measure_mono hi).trans_lt measure_Icc_lt_top).ne
  change len (S ∪ rev S 1) + len (S ∩ rev S 1) = len S + len (rev S 1) at hb
  rw [rev_len hs.meas,hs.mass] at hb
  apply le_trans _ (score_le_peak hs.fin 1)
  unfold score common
  linarith

theorem score_left (hs : S ⊆ Icc 0 1) (ht : 0 ≤ t) : score S t ≤ t := by
  have hi : common S S t ⊆ Icc 0 t := by
    intro x hx
    have h : t-x ∈ Icc (0:ℝ) 1 := hs hx.2
    exact ⟨(hs hx.1).1,by linarith [h.1]⟩
  have hm := measureReal_mono hi (μ := volume) measure_Icc_lt_top.ne
  rwa [Real.volume_real_Icc_of_le ht, sub_zero] at hm

theorem score_right (hs : S ⊆ Icc 0 1) (ht : t ≤ 2) : score S t ≤ 2-t := by
  have hi : common S S t ⊆ Icc (t-1) 1 := by
    intro x hx
    have h : t-x ∈ Icc (0:ℝ) 1 := hs hx.2
    exact ⟨by linarith [h.2],(hs hx.1).2⟩
  have hm := measureReal_mono hi (μ := volume) measure_Icc_lt_top.ne
  rwa [Real.volume_real_Icc_of_le (by linarith : t-1 ≤ 1),show 1-(t-1)=2-t by ring] at hm

/-- Fold the two tails of the graph together. Their slopes give
an upper bound M for the sum on an interval of length 2-M. -/
theorem Legal.tent (hs : Legal S p) : p^2 ≤ (2-peak S)*peak S := by
  let d := 2-peak S
  have hd : 1 ≤ d := by unfold d; linarith [hs.peak_le,hs.mass_le]
  have hd' : 0 ≤ d := by linarith
  obtain ⟨hi,he⟩ := hs.area
  have hb (t) (ht : t ∈ Ioc 0 d) : score S t + score S (t+d) ≤ peak S := by
    by_cases hh : t+d ≤ 2
    · have g := score_right hs.sub hh
      unfold d at g
      linarith only [g,score_left hs.sub ht.1.le]
    · rw [score_eq_zero hs.sub (show t+d ∉ Icc (0:ℝ) 2 from fun h => hh h.2),add_zero]
      exact score_le_peak hs.fin t
  calc
    _ = ∫ t in Icc 0 (d+d), score S t := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,he]
      intro t ht
      exact score_eq_zero hs.sub fun h => ht ⟨h.1,by linarith [h.2]⟩
    _ = ∫ t in (0:ℝ)..(d+d), score S t := by
      rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]
    _ = (∫ t in (0:ℝ)..d, score S t) + (∫ t in (0:ℝ)..d, score S (t+d)) := by
      rw [intervalIntegral.integral_comp_add_right,zero_add,
        intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    _ = ∫ t in Ioc (0:ℝ) d, score S t + score S (t+d) := by
      rw [intervalIntegral.integral_of_le hd',intervalIntegral.integral_of_le hd',
        integral_add hi.integrableOn (hi.comp_add_right d).integrableOn]
    _ ≤ ∫ _ in Ioc (0:ℝ) d, peak S :=
      setIntegral_mono_on (hi.add (hi.comp_add_right d)).integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hb
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le hd',sub_zero,smul_eq_mul]

theorem tent_lower (hp : 0 ≤ p) (hu : p ≤ 1) :
    1-Real.sqrt (1-p^2) ≤ delta p := by
  apply le_delta hp hu
  intro S hs
  have h := Real.le_sqrt_of_sq_le (show (1-peak S)^2 ≤ 1-p^2 by linarith only [hs.tent])
  linarith

theorem tent_half : 1-Real.sqrt 3/2 ≤ delta (1/2) := by
  refine le_trans ?_ (tent_lower (by norm_num) (by norm_num))
  have hh : Real.sqrt (1 - (1/2:ℝ)^2) ≤ Real.sqrt 3 / 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  linarith

theorem center_lower (hp : 0 ≤ p) (hu : p ≤ 1) : 2*p-1 ≤ delta p :=
  le_delta hp hu fun _ h => h.center

end Folding
