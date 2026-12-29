import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The score is the Lebesgue measure on the unfolded strip. The parameter
is twice the fold position. The ambient domain for the supremum is all of ℝ. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Folding

abbrev len (A : Set ℝ) : ℝ := volume.real A
def rev (A : Set ℝ) (t : ℝ) := (fun x => t - x) ⁻¹' A
def common (A B : Set ℝ) (t : ℝ) := A ∩ rev B t
def score (A : Set ℝ) (t : ℝ) := len (common A A t)
def peak (A : Set ℝ) := sSup (range (score A))

structure Legal (A : Set ℝ) (p : ℝ) : Prop where
  sub : A ⊆ Icc 0 1
  meas : NullMeasurableSet A volume
  mass : len A = p

def vals (p : ℝ) := {v : ℝ | ∃ A, Legal A p ∧ peak A = v}
def delta (p : ℝ) : ℝ := sInf (vals p)

variable {A B : Set ℝ} {p : ℝ}
theorem Legal.fin (h : Legal A p) : volume A < ∞ :=
  (measure_mono h.sub).trans_lt measure_Icc_lt_top

theorem score_nn (A : Set ℝ) (t : ℝ) : 0 ≤ score A t := measureReal_nonneg

theorem score_le (h : volume A < ∞) (t : ℝ) : score A t ≤ len A :=
  measureReal_mono inter_subset_left h.ne

theorem score_le_peak (h : volume A < ∞) (t : ℝ) : score A t ≤ peak A :=
  le_csSup (s := range (score A)) ⟨len A, by rintro _ ⟨u,rfl⟩; exact score_le h u⟩ ⟨t,rfl⟩

theorem peak_le {m : ℝ} (h : ∀ t, score A t ≤ m) : peak A ≤ m :=
  csSup_le (range_nonempty _) (by rintro _ ⟨u,rfl⟩; exact h u)

theorem peak_nn (h : volume A < ∞) : 0 ≤ peak A :=
  (score_nn A 0).trans (score_le_peak h _)

theorem score_eq_zero (h : A ⊆ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∉ Icc (0:ℝ) 2) :
    score A t = 0 := by
  have hz : common A A t = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨hx,hy⟩
    have hx' := h hx
    have hy' : t - x ∈ Icc (0:ℝ) 1 := h hy
    exact ht ⟨by linarith [hx'.1,hy'.1], by linarith [hx'.2,hy'.2]⟩
  unfold score len
  rw [hz, measureReal_empty]

theorem score_ae (h : A =ᵐ[volume] B) (t : ℝ) : score A t = score B t := by
  apply measureReal_congr
  exact ae_eq_set_inter h ((volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae_eq h)

theorem peak_ae (h : A =ᵐ[volume] B) : peak A = peak B := by
  unfold peak
  rw [funext (score_ae h)]

theorem rev_meas (h : MeasurableSet A) (t : ℝ) : MeasurableSet (rev A t) :=
  (volume.measurePreserving_sub_left t).measurable h

theorem rev_len (h : NullMeasurableSet A volume) (t : ℝ) : len (rev A t) = len A := by
  unfold len Measure.real rev
  rw [(volume.measurePreserving_sub_left t).measure_preimage h]

theorem rev_rev (A : Set ℝ) (t : ℝ) : rev (rev A t) t = A := by
  ext x
  change t - (t - x) ∈ A ↔ _
  rw [sub_sub_cancel]

theorem score_rev (h : MeasurableSet A) (s t : ℝ) :
    score (rev A s) t = score A (2*s-t) := by
  have he : common (rev A s) (rev A s) t = rev (common A A (2*s-t)) s := by
    ext x
    change (s-x ∈ A ∧ s-(t-x) ∈ A) ↔ (s-x ∈ A ∧ 2*s-t-(s-x) ∈ A)
    rw [show 2*s-t-(s-x) = s-(t-x) by ring]
  unfold score
  rw [he]
  exact rev_len (h.inter (rev_meas h _)).nullMeasurableSet _

theorem vals_bdd (p : ℝ) : BddBelow (vals p) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨S,h,rfl⟩
  exact peak_nn h.fin

theorem vals_nonempty (hx : 0 ≤ p) (hy : p ≤ 1) : (vals p).Nonempty := by
  refine ⟨_,Icc 0 p,⟨Icc_subset_Icc le_rfl hy,measurableSet_Icc.nullMeasurableSet,?_⟩,rfl⟩
  rw [len, Real.volume_real_Icc_of_le hx, sub_zero]

theorem delta_le (h : Legal A p) : delta p ≤ peak A :=
  csInf_le (vals_bdd _) ⟨A,h,rfl⟩

theorem le_delta (hx : 0 ≤ p) (hy : p ≤ 1) {b : ℝ}
    (h : ∀ S, Legal S p → b ≤ peak S) : b ≤ delta p :=
  le_csInf (vals_nonempty hx hy) (by rintro _ ⟨S,hS,rfl⟩; exact h S hS)

theorem delta_nn (hx : 0 ≤ p) (hy : p ≤ 1) : 0 ≤ delta p :=
  le_delta hx hy fun _ h => peak_nn h.fin

end Folding
