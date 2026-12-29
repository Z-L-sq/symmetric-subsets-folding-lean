import Five.Example
import Five.Tree0
import Five.Tree1
import Five.Tree2
import Five.Tree3
import Five.Tree4

/-! Sharp result on a union of at most five intervals. All trees are checked
by kernel reduction. The arithmetic generator is not part of the proof. -/
open Folding MeasureTheory Set
noncomputable section
namespace Five

theorem impossible {x : X} (h : Low x) : False := by
  obtain ⟨o,ho⟩ := h.has_base
  fin_cases o
  · exact h.reject specs_ok ho tree0_ok
  · exact h.reject specs_ok ho tree1_ok
  · exact h.reject specs_ok ho tree2_ok
  · exact h.reject specs_ok ho tree3_ok
  · exact h.reject specs_ok ho tree4_ok

theorem five_lower {S : Set ℝ} (hs : Legal S (1/2)) (hf : AtMostFive S) :
    ∃ t ∈ Icc (0:ℝ) 2, 3/14 ≤ score S t := by
  obtain ⟨I,ho,hl,hr,he⟩ := hf
  have h : Spread I := ⟨ho,hl,hr⟩
  have hm : len (strip I) = 1/2 := (measureReal_congr he.symm).trans hs.mass
  by_contra! bad
  apply impossible (h.low hm ?_)
  intro t
  rw [← score_ae he]
  by_cases ht : t ∈ Icc (0:ℝ) 2
  · exact bad t ht
  · rw [score_eq_zero hs.sub ht]
    norm_num

theorem five_peak : peak (strip Example.record) = 3/14 := by
  obtain ⟨t,_,ht⟩ := five_lower Example.legal Example.pieces
  exact le_antisymm Example.bound (ht.trans (score_le_peak Example.legal.fin t))

def values := {v : ℝ | ∃ S, Legal S (1/2) ∧ AtMostFive S ∧ peak S = v}

theorem five_minimum : IsLeast values (3/14) := by
  refine ⟨⟨_,Example.legal,Example.pieces,five_peak⟩,?_⟩
  rintro _ ⟨S,hs,hf,rfl⟩
  obtain ⟨t,_,ht⟩ := five_lower hs hf
  exact ht.trans (score_le_peak hs.fin t)

end Five
