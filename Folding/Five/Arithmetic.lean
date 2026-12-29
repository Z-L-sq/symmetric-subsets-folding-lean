import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Small integer linear certificate checker. The coordinates a,...,e
are lengths, f,...,i are gaps, and j is the unit (= 1/28 in this problem).
The order of variables and the sign convention are fixed throughout. -/
namespace Five
structure X where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

structure Good (x : X) : Prop where
  a : 0 ≤ x.a
  b : 0 ≤ x.b
  c : 0 ≤ x.c
  d : 0 ≤ x.d
  e : 0 ≤ x.e
  f : 0 ≤ x.f
  g : 0 ≤ x.g
  h : 0 ≤ x.h
  i : 0 ≤ x.i
  j : 0 < x.j
  mass : x.a+x.b+x.c+x.d+x.e = 14*x.j
  gaps : x.f+x.g+x.h+x.i ≤ 14*x.j

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

namespace Row

def add (u v : Row) : Row := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f,u.g+v.g,u.h+v.h,u.i+v.i,u.j+v.j⟩
def sub (u v : Row) : Row := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d,u.e-v.e,u.f-v.f,u.g-v.g,u.h-v.h,u.i-v.i,u.j-v.j⟩
def mul (m : ℕ) (u : Row) : Row := ⟨m*u.a,m*u.b,m*u.c,m*u.d,m*u.e,m*u.f,m*u.g,m*u.h,m*u.i,m*u.j⟩
def zero : Row := ⟨0,0,0,0,0,0,0,0,0,0⟩
def fallback : Row := ⟨0,0,0,0,0,0,0,0,0,-1⟩
def unit : Row := ⟨0,0,0,0,0,0,0,0,0,1⟩

noncomputable def eval (v : Row) (x : X) : ℝ :=
  (v.a : ℝ)*x.a + (v.b : ℝ)*x.b + (v.c : ℝ)*x.c + (v.d : ℝ)*x.d + (v.e : ℝ)*x.e + 
  (v.f : ℝ)*x.f + (v.g : ℝ)*x.g + (v.h : ℝ)*x.h + (v.i : ℝ)*x.i + (v.j : ℝ)*x.j

variable (u v : Row) (x : X)

@[simp] theorem eval_add : (u.add v).eval x = u.eval x + v.eval x := by
  simp only [eval,add,Int.cast_add]
  ring
@[simp] theorem eval_sub : (u.sub v).eval x = u.eval x - v.eval x := by
  simp only [eval,sub,Int.cast_sub]
  ring
@[simp] theorem eval_mul (m : ℕ) : (u.mul m).eval x = m * u.eval x := by
  simp only [eval,mul,Int.cast_mul,Int.cast_natCast]
  ring
@[simp] theorem eval_zero : zero.eval x = 0 := by simp [zero,eval]
@[simp] theorem eval_unit : unit.eval x = x.j := by simp [unit,eval]
@[simp] theorem eval_fallback : fallback.eval x = -x.j := by simp [fallback,eval]

def loW (r : Row) := min r.a (min r.b (min r.c (min r.d (r.e))))
def loG (r : Row) := min 0 (min r.f (min r.g (min r.h (r.i))))
def nonnegative (r : Row) : Bool := decide (0 ≤ 14*r.loW+14*r.loG+r.j)

theorem lower {x : X} (hx : Good x) (r : Row) (h : r.nonnegative = true) :
    0 ≤ r.eval x := by
  have hs : 0 ≤ 14*(r.loW:ℝ)+14*(r.loG:ℝ)+r.j := by
    rw [nonnegative,decide_eq_true_eq] at h
    exact_mod_cast h
  have hz : (r.loG:ℝ) ≤ 0 := by
    exact_mod_cast (show r.loG ≤ 0 from min_le_left _ _)
  have ha : (r.loW:ℝ) ≤ r.a := by
    exact_mod_cast (show r.loW ≤ r.a from min_le_left _ _)
  have hb : (r.loW:ℝ) ≤ r.b := by
    exact_mod_cast (show r.loW ≤ r.b from (min_le_right _ _).trans (min_le_left _ _))
  have hc : (r.loW:ℝ) ≤ r.c := by
    exact_mod_cast (show r.loW ≤ r.c from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd : (r.loW:ℝ) ≤ r.d := by
    exact_mod_cast (show r.loW ≤ r.d from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he : (r.loW:ℝ) ≤ r.e := by
    exact_mod_cast (show r.loW ≤ r.e from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (le_rfl)))))
  have hf : (r.loG:ℝ) ≤ r.f := by
    exact_mod_cast (show r.loG ≤ r.f from (min_le_right _ _).trans (min_le_left _ _))
  have hg : (r.loG:ℝ) ≤ r.g := by
    exact_mod_cast (show r.loG ≤ r.g from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh : (r.loG:ℝ) ≤ r.h := by
    exact_mod_cast (show r.loG ≤ r.h from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hi : (r.loG:ℝ) ≤ r.i := by
    exact_mod_cast (show r.loG ≤ r.i from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (le_rfl)))))
  unfold eval
  linarith only [mul_nonneg hs hx.j.le, congrArg (fun t => (r.loW:ℝ)*t) hx.mass,
    mul_le_mul_of_nonpos_left hx.gaps hz,
    mul_le_mul_of_nonneg_right ha hx.a,
    mul_le_mul_of_nonneg_right hb hx.b,
    mul_le_mul_of_nonneg_right hc hx.c,
    mul_le_mul_of_nonneg_right hd hx.d,
    mul_le_mul_of_nonneg_right he hx.e,
    mul_le_mul_of_nonneg_right hf hx.f,
    mul_le_mul_of_nonneg_right hg hx.g,
    mul_le_mul_of_nonneg_right hh hx.h,
    mul_le_mul_of_nonneg_right hi hx.i]

end Row

def Valid (x : X) (L : List Row) : Prop := ∃ r ∈ L, r.eval x < 0
def AllNeg (x : X) (L : List Row) : Prop := ∀ r ∈ L, r.eval x < 0

/-- Any chosen row is negative. A missing index yields the tautology -unit < 0. -/
def pick (L : List Row) (k : ℕ) : Row := L[k]?.getD Row.fallback

theorem pick_lt {x : X} (hx : Good x) {L : List Row} (hl : AllNeg x L) (k : ℕ) :
    (pick L k).eval x < 0 := by
  unfold pick
  cases he : L[k]? with
  | none => simpa using hx.j
  | some a => exact hl a (List.mem_of_getElem? he)

/-- Each 40-bit digit selects a row in the current list, and a positive
coefficient. All steps, including out-of-range inputs, are sound. -/
def one (L : List Row) (z : ℕ) : Row :=
  (pick L (z%256-1)).mul ((z/256)%4294967296+1)

def combo (L : List Row) (z : ℕ) : ℕ → Row
  | 0 => one L z
  | n+1 =>
    if z < 1099511627776 then one L z
    else (one L z).add (combo L (z/1099511627776) n)

theorem one_lt {x : X} (hx : Good x) {L : List Row} (hl : AllNeg x L) (z : ℕ) :
    (one L z).eval x < 0 := by
  rw [one,Row.eval_mul]
  exact mul_neg_of_pos_of_neg (by positivity) (pick_lt hx hl _)

theorem combo_lt {x : X} (hx : Good x) {L : List Row} (hl : AllNeg x L) (z n : ℕ) :
    (combo L z n).eval x < 0 := by
  induction n generalizing z with
  | zero => exact one_lt hx hl _
  | succ n ih =>
    rw [combo]
    split
    · exact one_lt hx hl _
    · rw [Row.eval_add]
      exact add_neg (one_lt hx hl _) (ih _)

inductive Tree where
  | tip : ℕ → Tree
  | fork : ℕ → List Tree → Tree

def checkAll (f : Row → Tree → Bool) : List Row → List Tree → Bool
  | [],_ => true
  | _::_,[] => false
  | r::rs,t::ts => f r t && checkAll f rs ts

def chooseCut (D : List (List Row)) (k : ℕ) := D[k]?.getD [Row.fallback]

def run (D : List (List Row)) : ℕ → List Row → Tree → Bool
  | _,L,.tip z => (combo L z 10).nonnegative
  | 0,_,.fork _ _ => false
  | n+1,L,.fork k ts =>
    checkAll (fun r t => run D n (r::L) t) (chooseCut D k) ts

theorem checkAll_sound {f : Row → Tree → Bool} {L : List Row} {ts : List Tree}
    (h : checkAll f L ts = true) {r : Row} (hr : r ∈ L) : ∃ t, f r t = true := by
  induction L generalizing ts with
  | nil => simp at hr
  | cons a as ih =>
    cases ts with
    | nil => simp [checkAll] at h
    | cons t ts =>
      rw [checkAll,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with e|e
      · exact ⟨t,e.symm ▸ h.1⟩
      · exact ih h.2 e

theorem run_sound {x : X} (hx : Good x) {D : List (List Row)}
    (hd : ∀ C ∈ D, Valid x C) {L : List Row} (hl : AllNeg x L) {t : Tree} {n : ℕ}
    (ht : run D n L t = true) : False := by
  induction n generalizing t L with
  | zero =>
    cases t with
    | tip z => exact (combo_lt hx hl z 10).not_ge (Row.lower hx _ ht)
    | fork k ts => simp [run] at ht
  | succ n ih =>
    cases t with
    | tip z => exact (combo_lt hx hl z 10).not_ge (Row.lower hx _ ht)
    | fork k ts =>
      have hv : Valid x (chooseCut D k) := by
        unfold chooseCut
        cases he : D[k]? with
        | none => exact ⟨Row.fallback,by simp,by simp [hx.j]⟩
        | some C => exact hd _ (List.mem_of_getElem? he)
      obtain ⟨r,hr,hneg⟩ := hv
      rw [run] at ht
      obtain ⟨t,h⟩ := checkAll_sound ht hr
      exact ih (L := r::L) (by simpa only [AllNeg,List.forall_mem_cons,hneg,true_and] using hl) h

end Five
