import Folding.Base

/-! A target contribution r from one ordered pair is equivalent (when
r > 0) to a closed interval of possible values of twice the fold position.
In the proof we only need the sufficient direction. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Folding

structure Seg where
  l : ℝ
  u : ℝ
  ord : l ≤ u

namespace Seg
def ink (X : Seg) := Ioo X.l X.u
def w (X : Seg) := X.u - X.l
def gap (X Y : Seg) := Y.l - X.u
def back (X : Seg) : Seg := ⟨-X.u, -X.l, neg_le_neg X.ord⟩

theorem len_ink (X : Seg) : len X.ink = X.w := Real.volume_real_Ioo_of_le X.ord
theorem meas (X : Seg) : MeasurableSet X.ink := measurableSet_Ioo
theorem fin (X : Seg) : volume X.ink < ∞ := measure_Ioo_lt_top
theorem width (X : Seg) : 0 ≤ X.w := sub_nonneg.mpr X.ord
theorem apart {X Y : Seg} (h : X.u ≤ Y.l) : Disjoint X.ink Y.ink :=
  Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (hx.2.le.trans h)) hy.1
theorem back_ink (X : Seg) : X.back.ink = rev X.ink 0 := by
  ext x
  change (-X.u < x ∧ x < -X.l) ↔ (X.l < 0-x ∧ 0-x < X.u)
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
@[simp] theorem w_back (X : Seg) : X.back.w = X.w := by
  unfold w back
  dsimp
  ring

def band (X Y : Seg) (v : ℝ) := Icc (X.l + Y.l + v) (X.u + Y.u - v)

theorem band_width {X Y : Seg} {v : ℝ} (hx : v ≤ X.w) (hy : v ≤ Y.w) :
    X.l + Y.l + v ≤ X.u + Y.u - v := by
  unfold w at hx hy
  linarith

theorem band_comm (X Y : Seg) (v : ℝ) : X.band Y v = Y.band X v := by
  unfold band
  rw [add_comm X.l,add_comm X.u]

theorem rev_ink (Y : Seg) (t : ℝ) : rev Y.ink t = Ioo (t-Y.u) (t-Y.l) := by
  ext x
  change (Y.l < t-x ∧ t-x < Y.u) ↔ t-Y.u < x ∧ x < t-Y.l
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem contributes {X Y : Seg} {t v : ℝ} (hx : v ≤ X.w) (hy : v ≤ Y.w)
    (h : t ∈ X.band Y v) : v ≤ len (common X.ink Y.ink t) := by
  have h₁ : X.l + Y.l + v ≤ t := h.1
  have h₂ : t ≤ X.u + Y.u - v := h.2
  unfold w at hx hy
  unfold common
  rw [rev_ink, ink, Ioo_inter_Ioo, len, Real.volume_real_Ioo]
  apply le_trans _ (le_max_left _ _)
  rw [le_sub_iff_add_le, le_min_iff, add_max, max_le_iff, max_le_iff]
  constructor <;> constructor <;> linarith

def pair (X Y : Seg) (t : ℝ) := common X.ink Y.ink t ∪ common Y.ink X.ink t

theorem pair_meas (X Y : Seg) (t : ℝ) : MeasurableSet (X.pair Y t) :=
  (X.meas.inter (rev_meas Y.meas t)).union (Y.meas.inter (rev_meas X.meas t))

theorem pair_len {X Y : Seg} {t v : ℝ} (d : Disjoint X.ink Y.ink)
    (hx : v ≤ X.w) (hy : v ≤ Y.w) (h : t ∈ X.band Y v) : 2*v ≤ len (X.pair Y t) := by
  have h' := contributes hx hy h
  have h'' := contributes hy hx ((band_comm X Y v) ▸ h)
  have di : Disjoint (common X.ink Y.ink t) (common Y.ink X.ink t) :=
    d.mono inter_subset_left inter_subset_left
  unfold pair len
  rw [measureReal_union di (Y.meas.inter (rev_meas X.meas _))
    ((measure_mono inter_subset_left).trans_lt X.fin).ne
    ((measure_mono inter_subset_left).trans_lt Y.fin).ne, two_mul]
  exact add_le_add h' h''

theorem pair_subset {X Y : Seg} {S : Set ℝ} (h : X.ink ⊆ S) (k : Y.ink ⊆ S)
    (t : ℝ) : X.pair Y t ⊆ common S S t := by
  rintro x (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨h a,k b⟩
  · exact ⟨k a,h b⟩

theorem disjoint_pairs {X Y Z T : Seg}
    (a : Disjoint X.ink Z.ink ∨ Disjoint Y.ink T.ink)
    (b : Disjoint X.ink T.ink ∨ Disjoint Y.ink Z.ink) (t : ℝ) :
    Disjoint (X.pair Y t) (Z.pair T t) := by
  have e {L R U V : Seg} (h : Disjoint L.ink U.ink ∨ Disjoint R.ink V.ink)
      {x : ℝ} (p : x ∈ common L.ink R.ink t) (q : x ∈ common U.ink V.ink t) : False := by
    rcases h with h|h
    · exact Set.disjoint_left.mp h p.1 q.1
    · exact Set.disjoint_left.mp h p.2 q.2
  refine Set.disjoint_left.mpr ?_
  rintro x (p|p) (q|q)
  · exact e a p q
  · exact e b p q
  · exact e b.symm p q
  · exact e a.symm p q

end Seg

open Seg

/-- All fold scores are strictly below the proposed threshold. -/
structure Low (S : Set ℝ) (r : ℝ) : Prop where
  fin : volume S < ∞
  lt : ∀ t, score S t < 4*r

variable {S : Set ℝ} {r : ℝ} {X Y U V : Seg}

theorem Low.single (H : Low S r) (hx : X.ink ⊆ S) : X.w < 4*r := by
  have h : X.l + X.l + X.w ≤ X.u + X.u - X.w := band_width le_rfl le_rfl
  have g : X.l + X.l + X.w ∈ X.band X X.w := ⟨le_rfl,h⟩
  have z : common X.ink X.ink (X.l+X.l+X.w) ⊆ common S S (X.l+X.l+X.w) :=
    fun _ p => ⟨hx p.1,hx p.2⟩
  exact ((contributes le_rfl le_rfl g).trans
    (measureReal_mono z ((measure_mono inter_subset_left).trans_lt H.fin).ne)).trans_lt (H.lt _)

theorem Low.two (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (d : Disjoint X.ink Y.ink) : X.w < 2*r ∨ Y.w < 2*r := by
  by_contra! h
  let t := X.l + Y.l + 2*r
  have g : t ∈ X.band Y (2*r) := ⟨le_rfl,band_width h.1 h.2⟩
  have B := (pair_len d h.1 h.2 g).trans (measureReal_mono (pair_subset hx hy t)
    ((measure_mono inter_subset_left).trans_lt H.fin).ne)
  have HH : len (common S S t) < 4*r := H.lt t
  linarith

theorem Low.combine (H : Low S r) {t a b : ℝ} {A B : Set ℝ}
    (hA : A ⊆ common S S t) (hB : B ⊆ common S S t) (d : Disjoint A B)
    (mb : MeasurableSet B) (ha : a ≤ len A) (hb : b ≤ len B) : a+b < 4*r := by
  have hf := (measure_mono (show common S S t ⊆ S from inter_subset_left)).trans_lt H.fin
  have z := measureReal_mono (union_subset hA hB) hf.ne
  rw [measureReal_union d mb ((measure_mono hA).trans_lt hf).ne
       ((measure_mono hB).trans_lt hf).ne] at z
  exact ((add_le_add ha hb).trans z).trans_lt (H.lt t)

/-- The two intervals of fold parameters giving the indicated contributions
must be strictly separated, even when they would just touch. -/
theorem separated {l u l' u' : ℝ} (h : l ≤ u) (k : l' ≤ u')
    (no : ∀ t, t ∈ Icc l u → t ∈ Icc l' u' → False) : u < l' ∨ u' < l := by
  by_contra! p
  exact no (max l l') ⟨le_max_left _ _,max_le h p.1⟩ ⟨le_max_right _ _,max_le p.2 k⟩

theorem Low.pp (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (hu : U.ink ⊆ S) (hv : V.ink ⊆ S)
    (d : Disjoint X.ink Y.ink) (e : Disjoint U.ink V.ink)
    (a : Disjoint X.ink U.ink ∨ Disjoint Y.ink V.ink)
    (b : Disjoint X.ink V.ink ∨ Disjoint Y.ink U.ink)
    (wx : r ≤ X.w) (wy : r ≤ Y.w) (wu : r ≤ U.w) (wv : r ≤ V.w) :
    X.u+Y.u-r < U.l+V.l+r ∨ U.u+V.u-r < X.l+Y.l+r := by
  apply separated (band_width wx wy) (band_width wu wv)
  intro t p q
  have hh := H.combine (pair_subset hx hy t) (pair_subset hu hv t)
    (disjoint_pairs a b t) (pair_meas U V t) (pair_len d wx wy p) (pair_len e wu wv q)
  linarith

theorem Low.ps (H : Low S r) (hx : X.ink ⊆ S) (hy : Y.ink ⊆ S)
    (hu : U.ink ⊆ S) (d : Disjoint X.ink Y.ink)
    (a : Disjoint X.ink U.ink ∨ Disjoint Y.ink U.ink)
    {m : ℝ} (wx : m ≤ X.w) (wy : m ≤ Y.w) (wu : 4*r-2*m ≤ U.w) :
    X.u+Y.u-m < U.l+U.l+(4*r-2*m) ∨ U.u+U.u-(4*r-2*m) < X.l+Y.l+m := by
  apply separated (band_width wx wy) (band_width wu wu)
  intro t p q
  have d' : Disjoint (X.pair Y t) (common U.ink U.ink t) :=
    (disjoint_pairs a a t).mono_right subset_union_left
  have sub : common U.ink U.ink t ⊆ common S S t := fun _ h => ⟨hu h.1,hu h.2⟩
  have hh := H.combine (pair_subset hx hy t) sub d' (U.meas.inter (rev_meas U.meas _))
    (pair_len d wx wy p) (contributes wu wu q)
  linarith

end Folding
