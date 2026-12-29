import Folding.Base

/-! Transfer from the standard unrestricted autocorrelation constant 1a.
Only the definition of that constant is used here. No external numerical
inequality is postulated. The supplemental cross-check imports a separate
proof of such an inequality and applies the theorem below. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Folding

/-- Same normalization as Constant1a.C1a. -/
def benchmark : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (-1/4)..(1/4), f x)^2 ≤
      sSup {∫ x, f (t-x) * f x | t ∈ Icc (-1/2:ℝ) (1/2)}}

def halfCopy (A : Set ℝ) := (fun x => 1/2+2*x) ⁻¹' A

theorem halfCopy_meas {A : Set ℝ} (ha : MeasurableSet A) :
    MeasurableSet (halfCopy A) :=
  ha.preimage (measurable_const.add (measurable_const.mul measurable_id))

theorem halfCopy_len {A : Set ℝ} (ha : MeasurableSet A) :
    len (halfCopy A) = len A/2 := by
  have he : halfCopy A = (fun x : ℝ => 2*x) ⁻¹' ((fun x => 1/2+x) ⁻¹' A) := rfl
  rw [he]
  unfold len Measure.real
  rw [Real.volume_preimage_mul_left (by norm_num : (2:ℝ) ≠ 0),
    (measurePreserving_add_left volume ((1:ℝ)/2)).measure_preimage ha.nullMeasurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num
  ring

theorem halfCopy_score {A : Set ℝ} (ha : MeasurableSet A) (t : ℝ) :
    (∫ x, (halfCopy A).indicator (1 : ℝ → ℝ) (t-x) *
      (halfCopy A).indicator (1 : ℝ → ℝ) x) = score A (1+2*t)/2 := by
  have he : common (halfCopy A) (halfCopy A) t = halfCopy (common A A (1+2*t)) := by
    ext x
    change (1/2+2*x ∈ A ∧ 1/2+2*(t-x) ∈ A) ↔ (1/2+2*x ∈ A ∧ 1+2*t-(1/2+2*x) ∈ A)
    rw [show 1+2*t-(1/2+2*x) = 1/2+2*(t-x) by ring]
  have hh : (fun x => (halfCopy A).indicator (1 : ℝ → ℝ) (t-x) *
      (halfCopy A).indicator (1 : ℝ → ℝ) x) =
      (common (halfCopy A) (halfCopy A) t).indicator (1 : ℝ → ℝ) := by
    funext x
    by_cases hx : x ∈ halfCopy A <;> by_cases hy : t-x ∈ halfCopy A <;>
      simp [Set.indicator,common,rev,hx,hy]
  have hm : MeasurableSet (common A A (1+2*t)) := ha.inter (rev_meas ha _)
  rw [hh,he]
  exact (integral_indicator_one (μ := volume) (halfCopy_meas hm)).trans (halfCopy_len hm)

theorem benchmark_bound {A : Set ℝ} {p : ℝ}
    (hs : Legal A p) (ha : MeasurableSet A) (hp : 0 < p) :
    benchmark ≤ 2*peak A/p^2 := by
  let T := halfCopy A
  have ht : MeasurableSet T := halfCopy_meas ha
  have hi : T ⊆ Icc (-1/4:ℝ) (1/4) := by
    intro x hx
    have g : 1/2+2*x ∈ Icc (0:ℝ) 1 := hs.sub hx
    exact ⟨by linarith [g.1], by linarith [g.2]⟩
  have hf : volume T < ∞ := (measure_mono hi).trans_lt measure_Icc_lt_top
  let f := T.indicator (1 : ℝ → ℝ)
  have h0 : 0 ≤ f := by
    intro x
    change (0:ℝ) ≤ T.indicator (1 : ℝ → ℝ) x
    by_cases hx : x ∈ T <;> simp [Set.indicator,hx]
  have h2 : MemLp f 2 volume := memLp_indicator_const _ ht 1 (Or.inr hf.ne)
  have he : (∫ x in (-1/4)..(1/4), f x) = p/2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1/4:ℝ) ≤ 1/4),
      ← integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · unfold f
      rw [integral_indicator_one ht,← hs.mass]
      exact halfCopy_len ha
    · exact fun x hx => Set.indicator_of_notMem (fun h => hx (hi h)) _
  have hm := peak_nn hs.fin
  apply Real.sSup_le _ (by positivity)
  intro C hc
  have hb := hc h0 h2
  rw [he] at hb
  have hg : C * (p/2)^2 ≤ peak A/2 := by
    apply hb.trans
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨t,_,rfl⟩
    unfold f T
    rw [halfCopy_score ha]
    exact div_le_div_of_nonneg_right (score_le_peak hs.fin _) (by norm_num)
  exact (le_div_iff₀ (by positivity : 0 < p^2)).mpr (by linarith only [hg])

theorem benchmark_lower {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    benchmark * p^2 / 2 ≤ delta p := by
  apply le_delta hp.le hu
  intro S hs
  let A := toMeasurable volume S ∩ Icc 0 1
  have he : A =ᵐ[volume] S := by
    have h := ae_eq_set_inter hs.meas.toMeasurable_ae_eq
      (Filter.EventuallyEq.rfl (f := Icc (0:ℝ) 1) (l := ae volume))
    rwa [inter_eq_self_of_subset_left hs.sub] at h
  have ha : MeasurableSet A := (measurableSet_toMeasurable _ _).inter measurableSet_Icc
  have hg : Legal A p := ⟨inter_subset_right,ha.nullMeasurableSet,
    (measureReal_congr he).trans hs.mass⟩
  have h := (le_div_iff₀ (by positivity : 0 < p^2)).mp (benchmark_bound hg ha hp)
  rw [peak_ae he] at h
  linarith

theorem benchmark_half : benchmark/8 ≤ delta (1/2) := by
  linarith only [benchmark_lower (by norm_num : (0:ℝ) < 1/2) (by norm_num)]

end Folding
