import Folding.Scale

/-! At any t, at most one block can meet its own reflection in positive
length. All other pairs are controlled by the separation of their periods. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Folding

variable {ι : Type} [Fintype ι] {a w : ι → ℝ} {h p B : ℝ}

abbrev patch (a : ι → ℝ) (h : ℝ) (i : ι) := Ioo (a i) (a i+h)

theorem one_diagonal [DecidableEq ι] (hh : 0 ≤ h)
    (hd : Pairwise fun i j => Disjoint (patch a h i) (patch a h j)) (t : ℝ) :
    (∑ i, ∑ j, if i=j then (if t/2 ∈ patch a h i then h else 0) else 0) ≤ h := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases he : ∃ i, t/2 ∈ patch a h i
  · obtain ⟨k,hk⟩ := he
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk]
    · intro i _ ne
      exact if_neg fun hi => Set.disjoint_left.mp (hd ne) hi hk
    · simp
  · push Not at he
    simp [he,hh]

theorem one_cross {T : Set ℝ} {x : ℝ} (hh : 0 ≤ h) (sub : T ⊆ Ioo x (x+h)) (t : ℝ) :
    cross T T t ≤ if t/2 ∈ Ioo x (x+h) then h else 0 := by
  split_ifs with ht
  · have m : len (Ioo x (x+h)) = h := by
      rw [len,Real.volume_real_Ioo_of_le (by linarith)]
      ring
    exact (measureReal_mono (inter_subset_left.trans sub) measure_Ioo_lt_top.ne).trans m.le
  · apply le_of_eq
    apply cross_zero
    intro y u v
    apply ht
    have f := sub u
    have g := sub v
    rw [mem_Ioo] at f g
    constructor <;> linarith

theorem realize_aux (hh : 0 < h)
    (hd : Pairwise fun i j => Disjoint (patch a h i) (patch a h j))
    (hin : ∀ i, patch a h i ⊆ Icc 0 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hm : (∑ i, w i) * h = p)
    (hb : ∀ t, weighted (patch a h) w t ≤ B) {K : ℕ} (hk : 0 < K) :
    delta p ≤ (B + h) + ((Fintype.card ι : ℝ)^2 * (4*h)) / K := by
  classical
  obtain ⟨N,hn,sep⟩ := scales (ι := ι) hk
  let T (i : ι) := stripes (a i) h (w i) (N i)
  have hs (i : ι) : T i ⊆ patch a h i := stripes_sub _ _ hh.le (hw i).2
  have hL : Legal (⋃ i, T i) p := by
    refine ⟨iUnion_subset fun i => (hs i).trans (hin i),
      MeasurableSet.nullMeasurableSet (MeasurableSet.iUnion fun _ => stripes_meas _ _ _ _),?_⟩
    unfold len
    rw [measureReal_iUnion_fintype (fun i j ne => (hd ne).mono (hs i) (hs j))
      (fun i => stripes_meas _ _ _ _)
      (fun i => ((measure_mono (hs i)).trans_lt measure_Ioo_lt_top).ne)]
    refine (Finset.sum_congr rfl (g := fun i => w i*h) ?_).trans ?_
    · intro i _
      exact (stripes_len (a i) (hk.trans_le (hn i)) hh.le (hw i).1 (hw i).2).trans
        (mul_comm _ _)
    · rw [← Finset.sum_mul,hm]
  refine (delta_le hL).trans (peak_le ?_)
  intro t
  let E (i j : ι) : ℝ := if i=j then (if t/2 ∈ patch a h i then h else 0) else 0
  let V (i j : ι) := (w i*w j) * cross (patch a h i) (patch a h j) t
  have step (i j : ι) :
      cross (T i) (T j) t ≤ (V i j + E i j) + 4*h/K := by
    by_cases ne : i=j
    · subst j
      have hV : 0 ≤ V i i := mul_nonneg (mul_self_nonneg _) measureReal_nonneg
      have z : cross (T i) (T i) t ≤ E i i := by
        simp only [E, if_true]
        exact one_cross hh.le (hs i) t
      linarith only [hV,z,show (0:ℝ) ≤ 4*h/K by positivity]
    · simp only [E, if_neg ne, add_zero]
      exact scaled_cross (a i) (a j) t hh.le (hw i) (hw j) hk (hn i) (hn j) (sep i j ne)
  refine (score_union_le T t).trans ((Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => step i j))).trans ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have E' : (∑ i, ∑ j, E i j) ≤ h := one_diagonal hh.le hd t
  have V' : (∑ i, ∑ j, V i j) ≤ B := hb t
  linarith only [E', V', show (Fintype.card ι:ℝ) * (Fintype.card ι * (4*h/K)) =
    ((Fintype.card ι:ℝ)^2*(4*h))/K by ring]

theorem shrink_error {X Y Z : ℝ} (h : ∀ k : ℕ, 0 < k → X ≤ Y + Z/(k:ℝ)) : X ≤ Y := by
  by_contra! e
  have pos : 0 < X-Y := sub_pos.mpr e
  obtain ⟨k,hk⟩ := exists_nat_gt (max (Z/(X-Y)) 0)
  have g := (div_lt_iff₀ pos).mp ((le_max_left _ _).trans_lt hk)
  have pk := (le_max_right _ _).trans_lt hk
  have sm : Z / k < X-Y := (div_lt_iff₀ pk).mpr (by linarith)
  have z := h k (by exact_mod_cast pk)
  linarith

theorem realize_cells (hh : 0 < h)
    (hd : Pairwise fun i j => Disjoint (patch a h i) (patch a h j))
    (hin : ∀ i, patch a h i ⊆ Icc 0 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hm : (∑ i, w i) * h = p)
    (hb : ∀ t, weighted (patch a h) w t ≤ B) : delta p ≤ B+h :=
  shrink_error fun _ hk => realize_aux hh hd hin hw hm hb hk

end Folding
