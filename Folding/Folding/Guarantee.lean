import Folding.Attainment
import Folding.Mix

/-! Identification of the overlap formulation with a largest guaranteed
measure of a reflection-invariant subset, including the endpoint of
the guarantee. Either exact density or density at least p may be used. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Folding

def Symmetric (B : Set ℝ) : Prop := ∃ t : ℝ, rev B t = B

def guaranteed (p : ℝ) : Set ℝ :=
  {q | ∀ A : Set ℝ, A ⊆ Icc 0 1 → NullMeasurableSet A volume → p ≤ len A →
    ∃ B ⊆ A, NullMeasurableSet B volume ∧ Symmetric B ∧ q ≤ len B}

theorem common_symmetric (A : Set ℝ) (t : ℝ) : rev (common A A t) t = common A A t := by
  ext x
  change (t-x ∈ A ∧ t-(t-x) ∈ A) ↔ (x ∈ A ∧ t-x ∈ A)
  rw [sub_sub_cancel,and_comm]

theorem symmetric_subset {A B : Set ℝ} (hb : B ⊆ A) {t : ℝ} (hr : rev B t = B) :
    B ⊆ common A A t := by
  intro x hx
  have hy : x ∈ rev B t := by rwa [hr]
  exact ⟨hb hx,hb hy⟩

theorem symmetric_problem {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    IsGreatest (guaranteed p) (delta p) := by
  constructor
  · intro A hsub hmeas hlen
    have ha : Legal A (len A) := ⟨hsub,hmeas,rfl⟩
    obtain ⟨t,_,he⟩ := ha.best_fold
    refine ⟨common A A t,inter_subset_left,?_,⟨t,common_symmetric _ _⟩,?_⟩
    · exact hmeas.inter (hmeas.preimage (volume.measurePreserving_sub_left t).quasiMeasurePreserving)
    · change delta p ≤ score A t
      rw [he]
      exact (monotone_delta hp.1 hlen ha.mass_le).trans (delta_le ha)
  · intro q hq
    apply le_delta hp.1 hp.2
    intro A ha
    obtain ⟨B,hb,_,⟨t,ht⟩,hg⟩ := hq A ha.sub ha.meas ha.mass.ge
    have hf : volume (common A A t) < ∞ := (measure_mono inter_subset_left).trans_lt ha.fin
    exact hg.trans ((measureReal_mono (symmetric_subset hb ht) hf.ne).trans
      (score_le_peak ha.fin _))

end Folding
