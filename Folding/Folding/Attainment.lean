import Folding.Slices

/-! A best fold exists for each fixed measurable strip. We make no
claim that a minimizing strip exists for the infimum over all strips. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Folding

variable {A : Set ℝ} {p : ℝ}

theorem continuous_score_borel (ha : MeasurableSet A) (fa : volume A < ∞) :
    Continuous (score A) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hp : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K,hk,ck,ek⟩ := ha.exists_isCompact_sdiff_lt fa.ne hp
  obtain ⟨U,hu,ou,fu,eu⟩ := ha.exists_isOpen_sdiff_lt fa.ne hp
  obtain ⟨d,hd,he⟩ := ck.exists_thickening_subset_open ou (hk.trans hu)
  have h (s r : ℝ) (hs : dist s r < d) : score A s - score A r < ε := by
    have sub : common A A s ⊆ common A A r ∪ rev (A \ K) s ∪ rev (U \ A) r := by
      rintro x ⟨hx,hy⟩
      by_cases g : r-x ∈ A
      · exact Or.inl (Or.inl ⟨hx,g⟩)
      by_cases hy' : s-x ∈ K
      · have hu' : r-x ∈ U := by
          apply he
          rw [Metric.mem_thickening_iff]
          refine ⟨s-x,hy',?_⟩
          rw [dist_sub_right,dist_comm]
          exact hs
        exact Or.inr ⟨hu',g⟩
      · exact Or.inl (Or.inr ⟨hy,hy'⟩)
    have h1 : volume (common A A r) < ∞ :=
      (measure_mono inter_subset_left).trans_lt fa
    have h2 : volume (rev (A \ K) s) < ∞ := by
      rw [rev,(volume.measurePreserving_sub_left _).measure_preimage
        (ha.diff ck.isClosed.measurableSet).nullMeasurableSet]
      exact (measure_mono sdiff_subset).trans_lt fa
    have h3 : volume (rev (U \ A) r) < ∞ := by
      rw [rev,(volume.measurePreserving_sub_left _).measure_preimage
        (ou.measurableSet.diff ha).nullMeasurableSet]
      exact (measure_mono sdiff_subset).trans_lt fu
    have hm := (measureReal_mono sub (measure_union_lt_top
        (measure_union_lt_top h1 h2) h3).ne).trans (measureReal_union_le _ _)
    have h' := hm.trans (add_le_add (measureReal_union_le _ _) le_rfl)
    change score A s ≤ score A r + len (rev (A \ K) s) + len (rev (U \ A) r) at h'
    rw [rev_len (ha.diff ck.isClosed.measurableSet).nullMeasurableSet,
        rev_len (ou.measurableSet.diff ha).nullMeasurableSet] at h'
    have k : len (A \ K) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal ek
    have u : len (U \ A) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal eu
    linarith
  refine ⟨d,hd,fun s hs => ?_⟩
  rw [Real.dist_eq,abs_sub_lt_iff]
  exact ⟨h s t hs,h t s (by rwa [dist_comm])⟩

theorem Legal.continuous_score (hs : Legal A p) : Continuous (score A) := by
  obtain ⟨T,_,hT,he⟩ := hs.meas.exists_measurable_superset_ae_eq
  rw [← funext (score_ae he)]
  exact continuous_score_borel hT ((measure_congr he).trans_lt hs.fin)

theorem Legal.best_fold (hs : Legal A p) :
    ∃ t ∈ Icc (0:ℝ) 2, score A t = peak A := by
  obtain ⟨s,hg,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) hs.continuous_score.continuousOn
  refine ⟨s,hg, le_antisymm (score_le_peak hs.fin s) (peak_le fun t => ?_)⟩
  by_cases ht : t ∈ Icc (0:ℝ) 2
  · exact hmax ht
  · rw [score_eq_zero hs.sub ht]
    exact score_nn _ _

end Folding
