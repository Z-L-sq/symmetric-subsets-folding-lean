import Folding.Gaps

/-! The exact lower bound for the four-interval problem. The four open
intervals may be empty, touch one another, and be modified on a null set. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Folding
open Seg

variable {S : Set ℝ} {r : ℝ} {A B C D : Seg}

namespace FourData

theorem edge (F : FourData S A B C D r) (H : Low S r) (hA : 2*r ≤ A.w) : False := by
  have ha := H.single F.hA
  have hb := (H.two F.hA F.hB (apart F.ab)).resolve_left (not_lt.mpr hA)
  have hc := (H.two F.hA F.hC (apart F.ac)).resolve_left (not_lt.mpr hA)
  have hd := (H.two F.hA F.hD (apart F.ad)).resolve_left (not_lt.mpr hA)
  have ht := F.total
  have h₁ : 3*r < A.w := by linarith
  have h₂ : r < B.w := by linarith
  have h₃ : r < C.w := by linarith
  have h₄ : r < D.w := by linarith
  have hr := F.pos
  have gx := H.large_small F.hA F.hB F.ab h₁ h₂ hb
  have gy := H.smalls F.hB F.hC F.hA F.bc (apart F.ab).symm
    (apart F.ac).symm h₂.le h₃.le (by linarith)
  have gz := H.smalls F.hC F.hD F.hA F.cd (apart F.ac).symm
    (apart F.ad).symm h₃.le h₄.le (by linarith)
  apply edge_arithmetic ht F.space ha hb hc hd (by linarith) gy gz
  · exact F.ends H (by linarith) h₂.le h₃.le h₄.le
  · have q := H.triple F.hA F.hB F.hC F.ab F.bc (m := C.w) (by linarith)
      le_rfl (by linarith)
    rcases q with q|q
    · left; linarith
    · right; linarith
  · have q := H.triple F.hB F.hC F.hD F.bc F.cd (m := 3*r-C.w) (by linarith)
      (by linarith) (by linarith)
    rcases q with q|q
    · left; linarith
    · right; linarith
  · have q := H.triple F.hA F.hB F.hD F.ab F.bd (m := D.w) (by linarith)
      le_rfl (by linarith)
    rw [gap_add B C D] at q
    rcases q with q|q
    · left; linarith
    · right; linarith

theorem middle (F : FourData S A B C D r) (H : Low S r) (hB : 2*r ≤ B.w) : False := by
  have hb := H.single F.hB
  have ha := (H.two F.hA F.hB (apart F.ab)).resolve_right (not_lt.mpr hB)
  have hc := (H.two F.hB F.hC (apart F.bc)).resolve_left (not_lt.mpr hB)
  have hd := (H.two F.hB F.hD (apart F.bd)).resolve_left (not_lt.mpr hB)
  have ht := F.total
  have h₁ : r < A.w := by linarith
  have h₂ : 3*r < B.w := by linarith
  have h₃ : r < C.w := by linarith
  have h₄ : r < D.w := by linarith
  have hr := F.pos
  have gx := H.small_large F.hA F.hB F.ab h₂ h₁ ha
  have gy := H.large_small F.hB F.hC F.bc h₂ h₃ hc
  have gz := H.smalls F.hC F.hD F.hB F.cd (apart F.bc).symm
    (apart F.bd).symm h₃.le h₄.le (by linarith)
  apply middle_arithmetic ht F.space ha hb hc hd (by linarith) (by linarith) gz
  · exact F.ends H h₁.le (by linarith) h₃.le h₄.le
  · have q := H.triple F.hA F.hB F.hC F.ab F.bc (m := r) h₁.le h₃.le (by linarith)
    rcases q with q|q
    · left; linarith
    · right; linarith
  · have q := H.triple F.hB F.hC F.hD F.bc F.cd (m := D.w) (by linarith)
      le_rfl (by linarith)
    rcases q with q|q
    · left; linarith
    · right; linarith

theorem reaches (F : FourData S A B C D r) (hm : MeasurableSet S) (hf : volume S < ∞) :
    ∃ t, 4*r ≤ score S t := by
  by_contra! h
  have H : Low S r := ⟨hf,h⟩
  have hA : A.w < 2*r := lt_of_not_ge (F.edge H)
  have hB : B.w < 2*r := lt_of_not_ge (F.middle H)
  have H' : Low (rev S 0) r := by
    refine ⟨?_, fun t => ?_⟩
    · unfold rev
      rw [(volume.measurePreserving_sub_left (0:ℝ)).measure_preimage hm.nullMeasurableSet]
      exact hf
    · rw [score_rev hm]
      exact h _
  have hC : C.back.w < 2*r := lt_of_not_ge (F.turn.middle H')
  have hD : D.back.w < 2*r := lt_of_not_ge (F.turn.edge H')
  rw [w_back] at hC hD
  linarith only [hA,hB,hC,hD,F.total,F.pos]

end FourData

def four (A B C D : Seg) := A.ink ∪ B.ink ∪ C.ink ∪ D.ink

theorem four_meas (A B C D : Seg) : MeasurableSet (four A B C D) :=
  ((A.meas.union B.meas).union C.meas).union D.meas

theorem four_fin (A B C D : Seg) : volume (four A B C D) < ∞ :=
  measure_union_lt_top (measure_union_lt_top (measure_union_lt_top A.fin B.fin) C.fin) D.fin

theorem four_len (ab : A.u ≤ B.l) (bc : B.u ≤ C.l) (cd : C.u ≤ D.l) :
    len (four A B C D) = A.w + B.w + C.w + D.w := by
  have ac := ab.trans (B.ord.trans bc)
  have bd := bc.trans (C.ord.trans cd)
  have ad := ab.trans (B.ord.trans bd)
  have dc : Disjoint (A.ink ∪ B.ink) C.ink :=
    Set.disjoint_union_left.mpr ⟨apart ac,apart bc⟩
  have dd : Disjoint (A.ink ∪ B.ink ∪ C.ink) D.ink :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨apart ad,apart bd⟩,apart cd⟩
  unfold four len
  rw [measureReal_union dd D.meas
        (measure_union_lt_top (measure_union_lt_top A.fin B.fin) C.fin).ne D.fin.ne,
      measureReal_union dc C.meas (measure_union_lt_top A.fin B.fin).ne C.fin.ne,
      measureReal_union (apart ab) B.meas A.fin.ne B.fin.ne]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) A.len_ink B.len_ink) C.len_ink) D.len_ink

/-- Up to null sets, the black region consists of at most four ordered
intervals in [0,1]. Width-zero intervals implement padding. -/
def AtMostFour (S : Set ℝ) : Prop :=
  ∃ A B C D : Seg, 0 ≤ A.l ∧ A.u ≤ B.l ∧ B.u ≤ C.l ∧ C.u ≤ D.l ∧
    D.u ≤ 1 ∧ S =ᵐ[volume] four A B C D

def fourValues := {v : ℝ | ∃ S, Legal S (1/2) ∧ AtMostFour S ∧ peak S = v}

/-- Every legal four-piece strip has an actual fold scoring at least 2/9. -/
theorem four_lower (hs : Legal S (1/2)) (hf : AtMostFour S) :
    ∃ t ∈ Icc (0:ℝ) 2, 2/9 ≤ score S t := by
  obtain ⟨A,B,C,D,ha,ab,bc,cd,hd,h⟩ := hf
  have eq := hs.mass
  rw [show len S = len (four A B C D) from measureReal_congr h, four_len ab bc cd] at eq
  have F : FourData (four A B C D) A B C D (1/18) := by
    refine ⟨?_,?_,?_,?_,ab,bc,cd,by linarith,by linarith,by norm_num⟩
    · exact fun x hx => Or.inl (Or.inl (Or.inl hx))
    · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
    · exact fun x hx => Or.inl (Or.inr hx)
    · exact fun x hx => Or.inr hx
  obtain ⟨t,ht⟩ := F.reaches (four_meas _ _ _ _) (four_fin _ _ _ _)
  rw [← score_ae h] at ht
  refine ⟨t,?_,by linarith⟩
  by_contra e
  rw [score_eq_zero hs.sub e] at ht
  norm_num at ht

end Folding
