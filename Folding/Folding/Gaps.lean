import Folding.Pairs

/-! Necessary inequalities on the three white gaps under a strict score bound. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Folding
open Seg

variable {S : Set ℝ} {r : ℝ} {A B C D X Y Z : Seg}

theorem gap_add (X Y Z : Seg) : X.gap Z = X.gap Y + Y.w + Y.gap Z := by
  unfold gap w
  ring

theorem Low.large_small (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (h : X.u ≤ Y.l) (hX : 3*r < X.w) (hY : r < Y.w)
    (k : Y.w < 2*r) : X.w + Y.w - 4*r < X.gap Y := by
  have g := H.ps hx hy hx (apart h) (Or.inr (apart h).symm)
    (show Y.w ≤ X.w by linarith) le_rfl (by linarith)
  unfold w gap at *
  rcases g with g | g <;> linarith [X.ord, Y.ord]

theorem Low.small_large (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (h : X.u ≤ Y.l) (hY : 3*r < Y.w) (hX : r < X.w)
    (k : X.w < 2*r) : X.w + Y.w - 4*r < X.gap Y := by
  have g := H.ps hx hy hy (apart h) (Or.inl (apart h))
    le_rfl (show X.w ≤ Y.w by linarith) (by linarith)
  unfold w gap at *
  rcases g with g | g <;> linarith [X.ord,Y.ord]

theorem Low.smalls (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (hz : Z.ink ⊆ S) (p : X.u ≤ Y.l) (dx : Disjoint X.ink Z.ink)
    (dy : Disjoint Y.ink Z.ink) (wx : r ≤ X.w) (wy : r ≤ Y.w)
    (wz : r ≤ Z.w) : Z.w - 2*r < X.gap Y := by
  have g := H.pp hx hz hy hz dx dy (Or.inl (apart p)) (Or.inl dx) wx wz wy wz
  unfold w gap at *
  rcases g with g|g <;> linarith [X.ord,Y.ord]

theorem Low.triple (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (hz : Z.ink ⊆ S) (p : X.u ≤ Y.l) (q : Y.u ≤ Z.l)
    {m : ℝ} (b : m ≤ X.w) (c : m ≤ Z.w) (d : 4*r-2*m ≤ Y.w) :
    Z.w + Y.w + m - 4*r < X.gap Y - Y.gap Z ∨
    X.w + Y.w + m - 4*r < Y.gap Z - X.gap Y := by
  have g := H.ps hx hz hy (apart (p.trans (Y.ord.trans q))) (Or.inl (apart p)) b c d
  unfold w gap at *
  rcases g with g|g
  · left; linarith
  · right; linarith

/-- Geometric data for the lower bound. The ink may contain further points. -/
structure FourData (S : Set ℝ) (A B C D : Seg) (r : ℝ) : Prop where
  hA : A.ink ⊆ S
  hB : B.ink ⊆ S
  hC : C.ink ⊆ S
  hD : D.ink ⊆ S
  ab : A.u ≤ B.l
  bc : B.u ≤ C.l
  cd : C.u ≤ D.l
  total : A.w + B.w + C.w + D.w = 9*r
  span : D.u - A.l ≤ 18*r
  pos : 0 < r

namespace FourData

theorem ac (F : FourData S A B C D r) : A.u ≤ C.l := F.ab.trans (B.ord.trans F.bc)
theorem bd (F : FourData S A B C D r) : B.u ≤ D.l := F.bc.trans (C.ord.trans F.cd)
theorem ad (F : FourData S A B C D r) : A.u ≤ D.l := F.ac.trans (C.ord.trans F.cd)
theorem space (F : FourData S A B C D r) : A.gap B + B.gap C + C.gap D ≤ 9*r := by
  have ht := F.total
  unfold w at ht
  unfold gap
  linarith only [ht,F.span]

theorem turn (F : FourData S A B C D r) :
    FourData (rev S 0) D.back C.back B.back A.back r := by
  have back {X : Seg} (h : X.ink ⊆ S) : X.back.ink ⊆ rev S 0 := by
    rw [back_ink]
    exact preimage_mono h
  refine ⟨back F.hD, back F.hC, back F.hB, back F.hA,
    neg_le_neg F.cd, neg_le_neg F.bc, neg_le_neg F.ab, ?_, ?_, F.pos⟩
  · simp only [w_back]
    linarith only [F.total]
  · simp only [Seg.back]
    linarith only [F.span]

theorem ends (F : FourData S A B C D r) (H : Low S r)
    (wa : r ≤ A.w) (wb : r ≤ B.w) (wc : r ≤ C.w) (wd : r ≤ D.w) :
    C.w + D.w - 2*r < A.gap B - C.gap D ∨
    A.w + B.w - 2*r < C.gap D - A.gap B := by
  have g := H.pp F.hA F.hD F.hB F.hC (apart F.ad) (apart F.bc)
    (Or.inl (apart F.ab)) (Or.inl (apart F.ac)) wa wd wb wc
  unfold w gap at *
  rcases g with g|g
  · left; linarith
  · right; linarith

end FourData

/-- Seven linear contradictions when the first interval is longest.
P compares AD and BC. Q, R and T compare a pair with a self-pair. -/
theorem edge_arithmetic {a b c d x y z r : ℝ}
    (h : a+b+c+d=9*r) (s : x+y+z ≤ 9*r)
    (ha : a < 4*r) (hb : b < 2*r) (hc : c < 2*r) (hd : d < 2*r)
    (gx : r < x) (gy : a-2*r < y) (gz : a-2*r < z)
    (P : c+d-2*r < x-z ∨ a+b-2*r < z-x)
    (Q : b+2*c-4*r < x-y ∨ a+b+c-4*r < y-x)
    (R : d-r < y-z ∨ b-r < z-y)
    (T : b+c+2*d-4*r < x-y-z ∨ a+b+d-c-4*r < y+z-x) : False := by
  rcases P with P|P
  · rcases Q with Q|Q
    · rcases R with R|R <;> rcases T with T|T <;> linarith
    · linarith
  · rcases Q with Q|Q <;> linarith

/-- Six linear contradictions when the second interval is longest. -/
theorem middle_arithmetic {a b c d x y z r : ℝ}
    (h : a+b+c+d=9*r) (s : x+y+z ≤ 9*r)
    (ha : a < 2*r) (hb : b < 4*r) (hc : c < 2*r) (hd : d < 2*r)
    (gx : r < x) (gy : r < y) (gz : b-2*r < z)
    (P : c+d-2*r < x-z ∨ a+b-2*r < z-x)
    (Q : b+c-3*r < x-y ∨ a+b-3*r < y-x)
    (R : c+2*d-4*r < y-z ∨ b+c+d-4*r < z-y) : False := by
  rcases P with P|P
  · rcases Q with Q|Q
    · rcases R with R|R <;> linarith
    · linarith
  · rcases Q with Q|Q
    · linarith
    · rcases R with R|R <;> linarith

end Folding
