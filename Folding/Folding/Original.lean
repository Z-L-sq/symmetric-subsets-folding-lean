import Folding.Guarantee

/-! Equation (1) of Martin and O'Bryant uses [0,1) and prescribes the
EXACT length of the symmetric subset. This module handles both details. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Folding

def clipped (B : Set ℝ) (c r : ℝ) : Set ℝ := B ∩ Icc (c-r) (c+r)

theorem clip_change (B : Set ℝ) (c r s : ℝ) :
    len (clipped B c r) - len (clipped B c s) ≤ 2*|r-s| := by
  have sub : clipped B c r ⊆ clipped B c s ∪ Icc (c-r) (c-s) ∪ Icc (c+s) (c+r) := by
    rintro x ⟨hx,hl,hu⟩
    rcases le_total x (c-s) with g|g
    · exact Or.inl (Or.inr ⟨hl,g⟩)
    rcases le_total x (c+s) with h|h
    · exact Or.inl (Or.inl ⟨hx,g,h⟩)
    · exact Or.inr ⟨h,hu⟩
  have hf : volume (clipped B c s) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hm := (measureReal_mono sub (measure_union_lt_top
    (measure_union_lt_top hf measure_Icc_lt_top) measure_Icc_lt_top).ne).trans
    (measureReal_union_le _ _)
  have g := hm.trans (add_le_add (measureReal_union_le _ _) le_rfl)
  rw [Real.volume_real_Icc, Real.volume_real_Icc] at g
  have hl : max (c-s-(c-r)) 0 ≤ |r-s| :=
    max_le (by linarith only [le_abs_self (r-s)]) (abs_nonneg _)
  have hr : max (c+r-(c+s)) 0 ≤ |r-s| :=
    max_le (by linarith only [le_abs_self (r-s)]) (abs_nonneg _)
  unfold len
  linarith only [g,hl,hr]

theorem clip_continuous (B : Set ℝ) (c : ℝ) :
    Continuous (fun r => len (clipped B c r)) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  refine ⟨ε/2,by positivity,fun s h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  rw [abs_sub_lt_iff]
  have g := clip_change B c r s
  rw [abs_sub_comm] at g
  exact ⟨by linarith only [h,clip_change B c s r], by linarith only [g,h]⟩

theorem clip_exact {B : Set ℝ} {t q : ℝ}
    (hb : B ⊆ Icc 0 1) (hm : NullMeasurableSet B volume)
    (ht : t ∈ Icc (0:ℝ) 2) (hs : rev B t = B) (hq : q ∈ Icc 0 (len B)) :
    ∃ C ⊆ B, NullMeasurableSet C volume ∧ Symmetric C ∧ len C = q := by
  have h0 : len (clipped B (t/2) 0) = 0 := by
    refine le_antisymm ((measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans ?_)
      measureReal_nonneg
    rw [Real.volume_real_Icc]
    simp
  have h1 : clipped B (t/2) 1 = B :=
    inter_eq_self_of_subset_left (hb.trans (Icc_subset_Icc
      (by linarith [ht.2]) (by linarith [ht.1])))
  have hq' : q ∈ Icc (len (clipped B (t/2) 0)) (len (clipped B (t/2) 1)) := by
    rwa [h0,h1]
  obtain ⟨r,_,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (clip_continuous B (t/2)).continuousOn hq'
  refine ⟨clipped B (t/2) r,inter_subset_left,hm.inter measurableSet_Icc.nullMeasurableSet,
    ⟨t,?_⟩,he⟩
  ext x
  have hx : t-x ∈ B ↔ x ∈ B := show x ∈ rev B t ↔ x ∈ B by rw [hs]
  change ((t-x ∈ B) ∧ t/2-r ≤ t-x ∧ t-x ≤ t/2+r) ↔
    (x ∈ B ∧ t/2-r ≤ x ∧ x ≤ t/2+r)
  rw [hx,and_congr_right_iff]
  intro _
  constructor <;> rintro ⟨g,h⟩ <;> constructor <;> linarith

def exactGuarantee (p : ℝ) : Set ℝ :=
  {q | ∀ A : Set ℝ, A ⊆ Ico 0 1 → NullMeasurableSet A volume → len A = p →
    ∃ B ⊆ A, NullMeasurableSet B volume ∧ Symmetric B ∧ len B = q}

theorem original_problem {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    IsGreatest (exactGuarantee p) (delta p) := by
  constructor
  · intro A hA hm hpA
    have ha : Legal A p := ⟨hA.trans Ico_subset_Icc_self,hm,hpA⟩
    obtain ⟨t,ht,he⟩ := ha.best_fold
    have hq : delta p ∈ Icc 0 (len (common A A t)) := by
      refine ⟨delta_nn hp.1 hp.2,?_⟩
      change delta p ≤ score A t
      rw [he]
      exact delta_le ha
    obtain ⟨C,hsub,hc⟩ := clip_exact (inter_subset_left.trans ha.sub)
      (hm.inter (hm.preimage (volume.measurePreserving_sub_left t).quasiMeasurePreserving))
      ht (common_symmetric _ _) hq
    exact ⟨C,hsub.trans inter_subset_left,hc⟩
  · intro q hq
    apply le_delta hp.1 hp.2
    intro A ha
    have he : (A ∩ Ico 0 1 : Set ℝ) =ᵐ[volume] A := by
      have h := ae_eq_set_inter (EventuallyEq.rfl (f := A) (l := ae volume))
        (Ico_ae_eq_Icc (a := (0:ℝ)) (b := 1))
      rwa [inter_eq_self_of_subset_left ha.sub] at h
    obtain ⟨B,hb,_,⟨t,ht⟩,hg⟩ := hq (A ∩ Ico 0 1) inter_subset_right
      (ha.meas.inter measurableSet_Ico.nullMeasurableSet) ((measureReal_congr he).trans ha.mass)
    have hf : volume (common A A t) < ∞ := (measure_mono inter_subset_left).trans_lt ha.fin
    rw [← hg]
    exact (measureReal_mono (symmetric_subset (hb.trans inter_subset_left) ht) hf.ne).trans
      (score_le_peak ha.fin _)

theorem original_sup {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    sSup (exactGuarantee p) = delta p := (original_problem hp).csSup_eq

end Folding
