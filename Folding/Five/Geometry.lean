import Five.Cuts
import Folding.Pairs
import Folding.Stripes
import Mathlib.Tactic.FinCases

/-! Geometric content of the five-interval result. The independent
arithmetic certificate is used only after we have derived the necessary
inequalities for an arbitrary real arrangement of intervals. -/
open Set MeasureTheory Folding
open scoped ENNReal
noncomputable section

namespace Five

abbrev Layout := Fin 5 → Seg
def strip (I : Layout) := ⋃ i, (I i).ink
def AtMostFive (S : Set ℝ) : Prop :=
  ∃ I : Layout, (∀ i j, i < j → (I i).u ≤ (I j).l) ∧
    0 ≤ (I 0).l ∧ (I 4).u ≤ 1 ∧ S =ᵐ[volume] strip I

def coord (I : Layout) : X :=
  ⟨(I 0).w,(I 1).w,(I 2).w,(I 3).w,(I 4).w,
    (I 0).gap (I 1),(I 1).gap (I 2),(I 2).gap (I 3),(I 3).gap (I 4),1/28⟩

theorem coord_w (I : Layout) (i : Fin 5) : (width i).eval (coord I) = (I i).w := by
  fin_cases i <;> norm_num [width,coord,Row.eval] <;> rfl

theorem coord_start (I : Layout) (i : Fin 5) :
    (start i).eval (coord I) = (I i).l - (I 0).l := by
  fin_cases i <;> norm_num [start,coord,Row.eval,Seg.w,Seg.gap] <;> ring_nf <;> rfl

theorem coord_stop (I : Layout) (i : Fin 5) :
    (stop i).eval (coord I) = (I i).u - (I 0).l := by
  rw [stop,Row.eval_add,coord_start,coord_w,Seg.w]
  ring

theorem coord_knot (I : Layout) (p : Pair) :
    (knot p).eval (coord I) = (I p.1).l+(I p.2).u - 2*(I 0).l := by
  rw [knot,Row.eval_add,coord_start,coord_stop]
  ring

structure Spread (I : Layout) : Prop where
  ord : ∀ i j, i < j → (I i).u ≤ (I j).l
  left : 0 ≤ (I 0).l
  right : (I 4).u ≤ 1

variable {I : Layout}

theorem Spread.disj (h : Spread I) : Pairwise fun i j => Disjoint (I i).ink (I j).ink := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with e|e
  · exact Seg.apart (h.ord _ _ e)
  · exact (Seg.apart (h.ord _ _ e)).symm

theorem Spread.monotone_left (h : Spread I) {i j : Fin 5} (he : i ≤ j) : (I i).l ≤ (I j).l := by
  rcases he.eq_or_lt with rfl|g
  · exact le_rfl
  · exact (I i).ord.trans (h.ord _ _ g)

theorem Spread.monotone_right (h : Spread I) {i j : Fin 5} (he : i ≤ j) : (I i).u ≤ (I j).u := by
  rcases he.eq_or_lt with rfl|g
  · exact le_rfl
  · exact (h.ord _ _ g).trans (I j).ord

theorem Spread.sub (h : Spread I) : strip I ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨i,hl,hr⟩ := mem_iUnion.mp hx
  exact ⟨h.left.trans ((h.monotone_left (Fin.zero_le i)).trans hl.le),
    hr.le.trans ((h.monotone_right (by omega : i ≤ 4)).trans h.right)⟩

theorem Spread.fin (h : Spread I) : volume (strip I) < ∞ :=
  (measure_mono h.sub).trans_lt measure_Icc_lt_top

theorem Spread.length (h : Spread I) :
    len (strip I) = (I 0).w+(I 1).w+(I 2).w+(I 3).w+(I 4).w := by
  rw [strip,len,measureReal_iUnion_fintype h.disj (fun i => (I i).meas) (fun i => (I i).fin.ne)]
  change ∑ i : Fin 5, len (I i).ink = _
  simp_rw [Seg.len_ink]
  norm_num [Fin.sum_univ_succ]
  ring_nf
  rfl

theorem Spread.good (h : Spread I) (he : len (strip I) = 1/2) : Good (coord I) := by
  rw [h.length] at he
  refine ⟨(I 0).width,(I 1).width,(I 2).width,(I 3).width,(I 4).width,
    sub_nonneg.mpr (h.ord 0 1 (by decide)),sub_nonneg.mpr (h.ord 1 2 (by decide)),
    sub_nonneg.mpr (h.ord 2 3 (by decide)),sub_nonneg.mpr (h.ord 3 4 (by decide)),
    by norm_num [coord],?_,?_⟩
  · simp only [coord]; linarith only [he]
  · simp only [coord,Seg.gap]
    simp only [Seg.w] at he
    linarith only [he,h.left,h.right]

theorem two_cross (A B : Seg) (t : ℝ) :
    A.w+B.w - |A.l+B.u-t| - |B.l+A.u-t| ≤ 2*cross A.ink B.ink t := by
  rw [Seg.ink,Seg.ink,cross_open,Seg.w,Seg.w]
  have ml : 2*min A.u (t-B.l) = A.u+(t-B.l)-|B.l+A.u-t| := by
    rcases le_total A.u (t-B.l) with e|e
    · rw [min_eq_left e,abs_of_nonpos (by linarith)];ring
    · rw [min_eq_right e,abs_of_nonneg (by linarith)];ring
  have mh : 2*max A.l (t-B.u) = A.l+(t-B.u)+|A.l+B.u-t| := by
    rcases le_total A.l (t-B.u) with e|e
    · rw [max_eq_right e,abs_of_nonpos (by linarith)];ring
    · rw [max_eq_left e,abs_of_nonneg (by linarith)];ring
  linarith only [ml,mh,le_max_left (min A.u (t-B.l) - max A.l (t-B.u)) 0]

def support (I : Layout) (s : ℝ) (p : Pair) := cross (I p.1).ink (I p.2).ink s
def loss (I : Layout) (t : ℝ) (p : Pair) :=
  (weight p).eval (coord I) - |(knot p).eval (coord I)-t|

theorem loss_pair (I : Layout) (p : Pair) (t : ℝ) :
    loss I t p + loss I t p.swap ≤ 2*support I (t+2*(I 0).l) p := by
  have g := two_cross (I p.1) (I p.2) (t+2*(I 0).l)
  simp only [loss,weight,coord_w,coord_knot,Prod.fst_swap,Prod.snd_swap,support]
  rw [show (I p.1).l+(I p.2).u-2*(I 0).l-t =
      (I p.1).l+(I p.2).u-(t+2*(I 0).l) by ring,
      show (I p.2).l+(I p.1).u-2*(I 0).l-t =
      (I p.2).l+(I p.1).u-(t+2*(I 0).l) by ring]
  linarith only [g]

theorem Spread.subScore (h : Spread I) {L : List Pair} (hn : L.Nodup) (s : ℝ) :
    (L.map (support I s)).sum ≤ score (strip I) s := by
  rw [← List.sum_toFinset _ hn]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => measureReal_nonneg)) ?_
  rw [Fintype.sum_prod_type]
  exact (sum_cross_both h.disj (fun i => (I i).meas) (fun i => (I i).fin)
    h.disj (fun i => (I i).meas) (fun i => (I i).fin) s).le

theorem sum_loss (I : Layout) (t : ℝ) (L : List Pair) :
    (L.map (loss I t)).sum =
      total (coord I) (L.map weight) - distSum (coord I) t (L.map knot) := by
  induction L with
  | nil => simp [total,distSum]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [total,distSum,List.map_cons,List.sum_cons,loss]
    ring

theorem Spread.deviation (h : Spread I) {L : List Pair} (hn : L.Nodup)
    (hp : (L.map Prod.swap).Perm L) (t : ℝ) :
    total (coord I) (L.map weight) - distSum (coord I) t (L.map knot) ≤
      score (strip I) (t+2*(I 0).l) := by
  rw [← sum_loss]
  let s := t+2*(I 0).l
  have g : (L.map (fun p => loss I t p + loss I t p.swap)).sum ≤
      (L.map (fun p => support I s p + support I s p)).sum :=
    List.sum_le_sum (fun p _ => by simpa [two_mul,s] using loss_pair I p t)
  have e : (L.map (fun p => loss I t p.swap)).sum = (L.map (loss I t)).sum := by
    simpa only [List.map_map,Function.comp_def] using (hp.map (loss I t)).sum_eq
  rw [List.sum_map_add,List.sum_map_add,e] at g
  change _ ≤ score (strip I) s
  linarith only [g,h.subScore hn s]

theorem restricted_center {S B : Set ℝ} {a b : ℝ} (fs : volume S < ∞)
    (hi : B ⊆ S) (hm : MeasurableSet B) (hab : a ≤ b) (hs : B ⊆ Icc a b) :
    2*len B - (b-a) ≤ score S (a+b) := by
  have h' : rev B (a+b) ⊆ Icc a b := by
    intro x hx
    have g : a+b-x ∈ Icc a b := hs hx
    exact ⟨by linarith [g.2],by linarith [g.1]⟩
  have hB : volume B < ∞ := (measure_mono hi).trans_lt fs
  have hC : volume (rev B (a+b)) < ∞ := (measure_mono h').trans_lt measure_Icc_lt_top
  have he := measureReal_union_add_inter (rev_meas hm (a+b)) hB.ne hC.ne
  change len (B ∪ rev B (a+b)) + score B (a+b) = len B + len (rev B (a+b)) at he
  rw [rev_len hm.nullMeasurableSet] at he
  have hu : len (B ∪ rev B (a+b)) ≤ b-a :=
    (measureReal_mono (union_subset hs h') measure_Icc_lt_top.ne).trans
      (Real.volume_real_Icc_of_le hab).le
  have hc : score B (a+b) ≤ score S (a+b) := cross_sub hi hi fs _
  linarith only [he,hu,hc]

theorem Spread.hull (h : Spread I) (p : Pair) (hp : p.1 ≤ p.2) :
    (envelope p).eval (coord I) ≤ score (strip I) ((I p.1).l+(I p.2).u) - 6*(coord I).j := by
  let L := (inside p).toFinset
  let B := ⋃ i ∈ L, (I i).ink
  have hB : MeasurableSet B :=
    L.finite_toSet.measurableSet_biUnion (f := fun i => (I i).ink) fun i _ => (I i).meas
  have hS : B ⊆ strip I := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hsub : B ⊆ Icc (I p.1).l (I p.2).u := by
    intro x hx
    obtain ⟨i,hi,hl,hr⟩ := mem_iUnion₂.mp hx
    have g : p.1 ≤ i ∧ i ≤ p.2 := of_decide_eq_true
      (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    exact ⟨(h.monotone_left g.1).trans hl.le,hr.le.trans (h.monotone_right g.2)⟩
  have hd : (L : Set (Fin 5)).PairwiseDisjoint (fun i => (I i).ink) :=
    fun _ _ _ _ e => h.disj e
  have dn : ∀ p : Pair, (inside p).Nodup := by decide
  have hl : len B = total (coord I) ((inside p).map width) := by
    unfold B len
    rw [measureReal_biUnion_finset hd (fun i _ => (I i).meas) (fun i _ => (I i).fin.ne)]
    change ∑ i ∈ (inside p).toFinset, len (I i).ink = _
    simp_rw [Seg.len_ink]
    rw [List.sum_toFinset _ (dn p)]
    simp [total,Function.comp_def,coord_w]
  have hc := restricted_center h.fin hS hB ((h.monotone_left hp).trans (I p.2).ord) hsub
  simp only [envelope,Row.eval_sub,Row.eval_mul,Row.eval_unit,eval_sumRows,
    coord_stop,coord_start,← hl]
  push_cast
  linarith only [hc]

theorem Spread.low (h : Spread I) (he : len (strip I) = 1/2)
    (hl : ∀ t : ℝ, score (strip I) t < 3/14) : Five.Low (coord I) := by
  have h0 : Folding.Low (strip I) (3/56) :=
    ⟨h.fin,fun t => by linarith only [hl t]⟩
  have sub (i : Fin 5) : (I i).ink ⊆ strip I := subset_iUnion (fun j => (I j).ink) i
  have heq : (coord I).j = 1/28 := rfl
  refine ⟨h.good he,?_,?_,?_,?_⟩
  · intro i
    rw [coord_w,heq]
    linarith only [h0.single (sub i)]
  · by_cases ha : ∀ i, (I i).w < 3/28
    · refine ⟨0,fun i _ => ?_⟩
      rw [coord_w,heq];linarith only [ha i]
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    refine ⟨j,fun i hij => ?_⟩
    rw [coord_w,heq]
    rcases h0.two (sub i) (sub j) (h.disj hij) with g|g <;> linarith only [g,hj]
  · intro p hp
    have g := h.hull p hp
    rw [heq] at g
    linarith only [g,hl ((I p.1).l+(I p.2).u)]
  · intro L hn hp t
    rw [heq]
    linarith only [h.deviation hn hp t,hl (t+2*(I 0).l)]

end Five
