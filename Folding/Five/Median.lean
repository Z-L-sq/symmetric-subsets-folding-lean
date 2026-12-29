import Five.Arithmetic

/-! The sum of absolute deviations at a median is a signed linear form.
It is the sum of the top half minus the sum of the bottom half. -/
namespace Five

def signed : List Row → ℕ → ℕ → ℕ → List Row
  | [],a,b,c => if a+b+c = 0 then [Row.zero] else []
  | v::vs,a,b,c =>
    (if a = 0 then [] else (signed vs (a-1) b c).map fun r => r.sub v) ++
    (if b = 0 then [] else (signed vs a (b-1) c).map fun r => r.add v) ++
    (if c = 0 then [] else signed vs a b (c-1))

noncomputable def total (x : X) (L : List Row) := (L.map (fun r => r.eval x)).sum
noncomputable def distSum (x : X) (t : ℝ) (L : List Row) :=
  (L.map (fun r => |r.eval x-t|)).sum

theorem signed_contains (x : X) {L P Q R : List Row} (hp : L.Perm (P++Q++R)) :
    ∃ w ∈ signed L P.length Q.length R.length, w.eval x = total x Q - total x P := by
  classical
  induction L generalizing P Q R with
  | nil =>
    have h := hp.length_eq
    simp only [List.length_append,List.length_nil] at h
    have hp : P = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : Q = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : R = [] := List.length_eq_zero_iff.mp (by omega)
    subst P Q R
    exact ⟨Row.zero,by simp [signed],by simp [total]⟩
  | cons v vs ih =>
    have hv := hp.mem_iff.mp (List.mem_cons_self (a := v) (l := vs))
    simp only [List.mem_append] at hv
    rw [signed]
    rcases hv with (h|h)|h
    · have he := List.perm_cons_erase h
      have p' : vs.Perm (P.erase v ++ Q ++ R) := by
        exact (hp.trans ((he.append_right Q).append_right R)).cons_inv
      obtain ⟨u,hu,heq⟩ := ih p'
      have len := he.length_eq
      rw [List.length_cons] at len
      refine ⟨u.sub v,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_))),?_⟩
      · rw [len,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨u,hu,rfl⟩
      · have s : total x P = v.eval x + total x (P.erase v) :=
          by simpa [total] using (he.map (fun r : Row => r.eval x)).sum_eq
        rw [Row.eval_sub,heq,s]
        ring
    · have he := List.perm_cons_erase h
      have p' : vs.Perm (P ++ Q.erase v ++ R) := by
        have g : (P++Q).Perm (v::(P++Q.erase v)) :=
          (he.append_left P).trans List.perm_middle
        exact (hp.trans (g.append_right R)).cons_inv
      obtain ⟨u,hu,heq⟩ := ih p'
      have len := he.length_eq
      rw [List.length_cons] at len
      refine ⟨u.add v,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_))),?_⟩
      · rw [len,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨u,hu,rfl⟩
      · have s : total x Q = v.eval x + total x (Q.erase v) :=
          by simpa [total] using (he.map (fun r : Row => r.eval x)).sum_eq
        rw [Row.eval_add,heq,s]
        ring
    · have he := List.perm_cons_erase h
      have p' : vs.Perm (P ++ Q ++ R.erase v) := by
        exact ((hp.trans (he.append_left (P++Q))).trans List.perm_middle).cons_inv
      obtain ⟨u,hu,heq⟩ := ih p'
      have len := he.length_eq
      rw [List.length_cons] at len
      refine ⟨u,List.mem_append.mpr (Or.inr ?_),heq⟩
      rwa [len,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]

theorem left_sum (x : X) (t : ℝ) (L : List Row) (h : ∀ u ∈ L, u.eval x ≤ t) :
    distSum x t L = L.length * t - total x L := by
  induction L with
  | nil => simp [distSum,total]
  | cons a as ih =>
    have he : distSum x t (a::as) = |a.eval x-t| + distSum x t as := rfl
    have ht : total x (a::as) = a.eval x + total x as := rfl
    rw [he,ht,abs_of_nonpos (sub_nonpos.mpr (h _ (by simp))),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),List.length_cons]
    push_cast
    ring

theorem right_sum (x : X) (t : ℝ) (L : List Row) (h : ∀ u ∈ L, t ≤ u.eval x) :
    distSum x t L = total x L - L.length*t := by
  induction L with
  | nil => simp [distSum,total]
  | cons a as ih =>
    have he : distSum x t (a::as) = |a.eval x-t| + distSum x t as := rfl
    have ht : total x (a::as) = a.eval x + total x as := rfl
    rw [he,ht,abs_of_nonneg (sub_nonneg.mpr (h _ (by simp))),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),List.length_cons]
    push_cast
    ring

def choices (L : List Row) := signed L (L.length/2) (L.length/2) (L.length%2)

theorem median_exists (x : X) (L : List Row) :
    ∃ t : ℝ, ∃ w ∈ choices L, w.eval x = distSum x t L := by
  classical
  let le := fun a b : Row => decide (a.eval x ≤ b.eval x)
  let S := L.mergeSort le
  have perm : L.Perm S := (List.mergeSort_perm _ _).symm
  have sorted : S.Pairwise (fun a b => a.eval x ≤ b.eval x) := by
    have h := List.pairwise_mergeSort (le := le) (by
      intro a b c
      simp only [le,decide_eq_true_eq]
      exact le_trans) (by
        intro a b
        simpa only [le,Bool.or_eq_true,decide_eq_true_eq] using le_total (a.eval x) (b.eval x)) L
    simpa only [S,le,decide_eq_true_eq] using h
  let m := L.length/2
  let P := S.take m
  have plen : P.length = m := by
    unfold P m
    rw [List.length_take,← perm.length_eq,min_eq_left (by omega)]
  have h : P ++ S.drop m = S := List.take_append_drop m S
  cases he : S.drop m with
  | nil =>
    have hn : L = [] := by
      have hz := congrArg List.length he
      rw [List.length_drop,← perm.length_eq,List.length_nil] at hz
      exact List.length_eq_zero_iff.mp (by unfold m at hz;omega)
    subst L
    exact ⟨0,Row.zero,by simp [choices,signed],by simp [distSum]⟩
  | cons v vs =>
    rw [he] at h
    rw [← h] at sorted perm
    let t := v.eval x
    have ord := List.pairwise_append.mp sorted
    have lo : ∀ u ∈ P, u.eval x ≤ t := fun u hu => ord.2.2 _ hu _ (by simp)
    have hi : ∀ u ∈ vs, t ≤ u.eval x := (List.pairwise_cons.mp ord.2.1).1
    have eq : distSum x t L = distSum x t P + distSum x t (v::vs) := by
      unfold distSum
      rw [(perm.map _).sum_eq,List.map_append,List.sum_append]
    have lens := perm.length_eq
    rw [List.length_append,plen,List.length_cons] at lens
    by_cases par : L.length%2 = 0
    · have pv : (v::vs).length = m := by
        rw [List.length_cons]; unfold m at *; omega
      have hp : L.Perm (P ++ (v::vs) ++ []) := by simpa using perm
      obtain ⟨w,hw,hh⟩ := signed_contains x hp
      refine ⟨t,w,?_,?_⟩
      · rw [choices,par]; simpa only [plen,pv,List.length_nil] using hw
      · have hin : ∀ u ∈ v::vs, t ≤ u.eval x := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl|e
          · exact le_rfl
          · exact hi _ e
        rw [hh,eq,left_sum _ _ _ lo,right_sum _ _ _ hin,plen,pv]
        ring
    · have pv : vs.length = m := by unfold m at *;omega
      have hp : L.Perm (P ++ vs ++ [v]) := by
        rw [List.append_assoc]
        apply perm.trans
        exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [v]))
      obtain ⟨w,hw,hh⟩ := signed_contains x hp
      refine ⟨t,w,?_,?_⟩
      · rw [choices,show L.length%2 = 1 by omega]
        simpa only [plen,pv,List.length_cons,List.length_nil] using hw
      · have e : distSum x t (v::vs) = distSum x t vs := by simp [distSum,t]
        rw [hh,eq,e,left_sum _ _ _ lo,right_sum _ _ _ hi,plen,pv]
        ring

end Five
