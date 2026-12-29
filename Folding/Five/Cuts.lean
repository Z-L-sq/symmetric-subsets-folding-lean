import Five.Median

/-! Geometry-independent clause generation. The target is six units
on a strip of length twenty-eight, with black length fourteen. -/
namespace Five

abbrev Pair := Fin 5 × Fin 5

def width (i : Fin 5) : Row :=
  match i.val with
  | 0 => ⟨1,0,0,0,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0,0,0,0⟩
  | _ => ⟨0,0,0,0,1,0,0,0,0,0⟩

def start (i : Fin 5) : Row :=
  match i.val with
  | 0 => ⟨0,0,0,0,0,0,0,0,0,0⟩
  | 1 => ⟨1,0,0,0,0,1,0,0,0,0⟩
  | 2 => ⟨1,1,0,0,0,1,1,0,0,0⟩
  | 3 => ⟨1,1,1,0,0,1,1,1,0,0⟩
  | _ => ⟨1,1,1,1,0,1,1,1,1,0⟩

def stop (i : Fin 5) := (start i).add (width i)
def knot (p : Pair) := (start p.1).add (stop p.2)
def weight (p : Pair) := width p.1

def sumRows : List Row → Row
  | [] => Row.zero
  | a::as => a.add (sumRows as)

theorem eval_sumRows (x : X) (L : List Row) : (sumRows L).eval x = total x L := by
  induction L with
  | nil => simp [sumRows,total]
  | cons a as ih =>
    simp only [sumRows,Row.eval_add,ih]
    rfl

def inside (p : Pair) :=
  (List.finRange 5).filter fun i => decide (p.1 ≤ i ∧ i ≤ p.2)

def envelope (p : Pair) := (((sumRows ((inside p).map width)).mul 2).sub
  ((stop p.2).sub (start p.1))).sub (Row.unit.mul 6)

def spans : List Pair := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def base (o : Fin 5) : List Row :=
  ((List.finRange 5).map fun i => (width i).sub (Row.unit.mul 6)) ++
  (((List.finRange 5).filter (· != o)).map fun i => (width i).sub (Row.unit.mul 3)) ++
  (spans.map envelope)

structure Low (x : X) extends Good x where
  short : ∀ i, (width i).eval x < 6*x.j
  unique : ∃ o, ∀ i, i ≠ o → (width i).eval x < 3*x.j
  span : ∀ p : Pair, p.1 ≤ p.2 → (envelope p).eval x < 0
  deviation : ∀ L : List Pair, L.Nodup → (L.map Prod.swap).Perm L → ∀ t : ℝ,
    total x (L.map weight) - distSum x t (L.map knot) < 6*x.j

theorem Low.has_base {x : X} (h : Low x) : ∃ o, AllNeg x (base o) := by
  obtain ⟨o,ho⟩ := h.unique
  refine ⟨o,?_⟩
  intro r hr
  simp only [base,List.mem_append,List.mem_map] at hr
  rcases hr with (⟨i,_,rfl⟩|⟨i,hi,rfl⟩)|⟨p,hp,rfl⟩
  · simpa using sub_neg.mpr (h.short i)
  · have ne : i ≠ o := by simpa using (List.mem_filter.mp hi).2
    simpa using sub_neg.mpr (ho _ ne)
  · have hv : spans.all (fun q => decide (q.1 ≤ q.2)) = true := by decide
    exact h.span _ (of_decide_eq_true (List.all_eq_true.mp hv _ hp))

/-- A clause contains its list of ordered pairs and a smaller collection
of linear alternatives. Every balanced choice of signs must be covered. -/
structure Spec where
  pairs : List Pair
  rows : List Row

def expression (L : List Pair) (w : Row) :=
  ((sumRows (L.map weight)).sub w).sub (Row.unit.mul 6)

def suitable (s : Spec) : Bool :=
  decide s.pairs.Nodup && decide ((s.pairs.map Prod.swap).Perm s.pairs) &&
  (choices (s.pairs.map knot)).all fun w =>
    s.rows.any fun r => ((expression s.pairs w).sub r).nonnegative

theorem Low.valid {x : X} (h : Low x) {s : Spec} (hs : suitable s = true) :
    Valid x s.rows := by
  simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at hs
  obtain ⟨t,w,hw,hv⟩ := median_exists x (s.pairs.map knot)
  obtain ⟨r,hr,he⟩ := hs.2 _ hw
  have hg := Row.lower h.toGood _ he
  simp only [expression,Row.eval_sub,Row.eval_mul,Row.eval_unit,eval_sumRows,hv] at hg
  push_cast at hg
  refine ⟨r,hr,?_⟩
  linarith only [hg,h.deviation s.pairs hs.1.1 hs.1.2 t]

theorem Low.reject {x : X} (h : Low x) {D : List Spec} (hd : D.all suitable = true)
    {L : List Row} (hl : AllNeg x L) {t : Tree} {n : ℕ}
    (ht : run (D.map Spec.rows) n L t = true) : False := by
  apply run_sound h.toGood _ hl ht
  intro C hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  exact h.valid (List.all_eq_true.mp hd s hs)

end Five
