import Folding.Black
import Folding.Original

/-! The finite optimum over exactly m black cells in a row of 2m cells
tends to the value of the original problem. A compact set and an open set
give approximation at fixed mass, simultaneously at every fold. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Folding

variable {A B K U : Set ℝ} {p ε : ℝ} {m n : ℕ}

theorem peak_change (ha : Legal A p) (hb : Legal B p)
    (ma : MeasurableSet A) (mb : MeasurableSet B) :
    peak B ≤ peak A + 2*len (B \ A) := by
  apply peak_le
  intro t
  have sub : common B B t ⊆ common A A t ∪ (B \ A) ∪ rev (B \ A) t := by
    rintro x ⟨hx,hy⟩
    by_cases h : x ∈ A
    · by_cases g : t-x ∈ A
      · exact Or.inl (Or.inl ⟨h,g⟩)
      · exact Or.inr ⟨hy,g⟩
    · exact Or.inl (Or.inr ⟨hx,h⟩)
  have f : volume (common A A t) < ∞ := (measure_mono inter_subset_left).trans_lt ha.fin
  have g : volume (B \ A) < ∞ := (measure_mono sdiff_subset).trans_lt hb.fin
  have h : volume (rev (B \ A) t) < ∞ := by
    rw [rev,(volume.measurePreserving_sub_left _).measure_preimage (mb.diff ma).nullMeasurableSet]
    exact g
  have r := (measureReal_mono sub (measure_union_lt_top (measure_union_lt_top f g) h).ne).trans
    (measureReal_union_le _ _)
  have k := r.trans (add_le_add (measureReal_union_le _ _) le_rfl)
  change score B t ≤ score A t + len (B \ A) + len (rev (B \ A) t) at k
  rw [rev_len (mb.diff ma).nullMeasurableSet] at k
  linarith only [k,score_le_peak ha.fin t]

theorem equal_excess (ha : Legal A p) (hb : Legal B p)
    (ma : MeasurableSet A) (mb : MeasurableSet B) : len (B \ A) = len (A \ B) := by
  have g := measureReal_sdiff_add_inter ma hb.fin.ne
  have h := measureReal_sdiff_add_inter mb ha.fin.ne
  rw [inter_comm] at g
  unfold len
  have a := ha.mass
  have b := hb.mass
  unfold len at a b
  linarith only [a,b,g,h]

theorem tiled_sandwich (hK : K ⊆ Ico 0 1) {η : ℝ} (hu : Metric.thickening η K ⊆ U)
    (hn : 0 < n) (he : 1/(n:ℝ) < η) :
    ∃ s : Finset (Fin n), K ⊆ tiled s ∧ tiled s ⊆ U := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => (K ∩ pixel i).Nonempty)
  have ht : 0 < 1/(n:ℝ) := by positivity
  have hf : (n:ℝ)*(1/n) = 1 := by field_simp
  refine ⟨s,?_,?_⟩
  · intro x hx
    have g := hx
    rw [← piece_union hK ht hf] at g
    obtain ⟨i,hi,hy⟩ := mem_iUnion.mp g
    have gi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hi,hy⟩
    exact mem_iUnion₂.mpr ⟨i,gi,hy⟩
  · intro x hx
    obtain ⟨i,hi,hxl,hxu⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hyl,hyu⟩ := (Finset.mem_filter.mp hi).2
    apply hu
    rw [Metric.mem_thickening_iff]
    refine ⟨y,hy,?_⟩
    rw [Real.dist_eq,abs_sub_lt_iff]
    constructor <;> linarith

theorem adjust_size (s : Finset (Fin (2*m))) :
    ∃ r : Finset (Fin (2*m)), r.card = m ∧ (s ⊆ r ∨ r ⊆ s) := by
  rcases le_total s.card m with h|h
  · obtain ⟨r,u,v⟩ := Finset.exists_superset_card_eq h (by rw [Fintype.card_fin];omega)
    exact ⟨r,v,Or.inl u⟩
  · obtain ⟨r,_,u,v⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset s)
      (by simp : (∅ : Finset (Fin (2*m))).card ≤ m) h
    exact ⟨r,v,Or.inr u⟩

theorem tiled_approx (ha : Legal A (1/2)) (ma : MeasurableSet A) (hs : A ⊆ Ico 0 1)
    (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ s : Finset (Fin (2*m)), s.card = m ∧
      len (tiled s \ A) < ε := by
  have hp : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨K,hk,ck,ek⟩ := ma.exists_isCompact_sdiff_lt ha.fin.ne hp
  obtain ⟨U,hu,ou,fu,eu⟩ := ma.exists_isOpen_sdiff_lt ha.fin.ne hp
  obtain ⟨d,hd,hU⟩ := ck.exists_thickening_subset_open ou (hk.trans hu)
  have lim := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (gt_mem_nhds hd)] with m hm hg
  have ht : 1/((2*m:ℕ):ℝ) < d :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : (0:ℝ)<m)
      (by exact_mod_cast (show m ≤ 2*m by omega))) hg
  obtain ⟨s,h1,h2⟩ := tiled_sandwich (hk.trans hs) hU (by positivity) ht
  obtain ⟨r,hr,hh⟩ := adjust_size s
  refine ⟨r,hr,?_⟩
  rcases hh with h|h
  · rw [equal_excess ha (tiled_legal hm hr) ma (tiled_meas r)]
    have g : A \ tiled r ⊆ A \ K :=
      fun _ hx => ⟨hx.1,fun hy => hx.2 (tiled_mono h (h1 hy))⟩
    exact lt_of_le_of_lt (measureReal_mono g ((measure_mono sdiff_subset).trans_lt ha.fin).ne)
      (ENNReal.toReal_lt_of_lt_ofReal ek)
  · have g : tiled r \ A ⊆ U \ A := fun _ hx => ⟨h2 (tiled_mono h hx.1),hx.2⟩
    exact lt_of_le_of_lt (measureReal_mono g ((measure_mono sdiff_subset).trans_lt fu).ne)
      (ENNReal.toReal_lt_of_lt_ofReal eu)

theorem black_limit : Tendsto blackMesh atTop (𝓝 (delta (1/2))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h : delta (1/2) < delta (1/2) + ε/2 := by linarith
  obtain ⟨_,⟨S,hs,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (vals_nonempty
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) h
  obtain ⟨A,ma,hsub,hmass,hpeak⟩ := borel_copy hs
  have ha : Legal A (1/2) := ⟨hsub.trans Ico_subset_Icc_self,ma.nullMeasurableSet,hmass⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tiled_approx ha ma hsub (by positivity : 0 < ε/4)] with m hm g
  obtain ⟨s,hc,hg⟩ := g
  have hle := (black_lower hm hc).trans (peak_change ha (tiled_legal hm hc) ma (tiled_meas s))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (black_upper hm))]
  linarith only [hle,hpeak,hg,hu]

theorem original_black_limit :
    Tendsto blackMesh atTop (𝓝 (sSup (exactGuarantee (1/2)))) := by
  rw [original_sup (by norm_num : (1/2:ℝ) ∈ Icc 0 1)]
  exact black_limit

theorem original_bounds :
    1-Real.sqrt 3/2 ≤ sSup (exactGuarantee (1/2)) ∧
      sSup (exactGuarantee (1/2)) ≤ 2114144937693065 / 11047892835893248 ∧
      sSup (exactGuarantee (1/2)) < Real.pi/16 := by
  rw [original_sup (by norm_num : (1/2:ℝ) ∈ Icc 0 1)]
  exact ⟨tent_half, fine_upper, below_original⟩

end Folding
