module

public import Wilf.Six.Charge.Memo

/-! A second evaluation order for the same closed Boolean. In
particular, changing how values are cached cannot change the goal. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits Sumset

abbrev Grid := ℕ → ℕ → ℤ

def incoming (P : Schedule) (X : Letters) (k : ℕ) : Grid :=
  ∑ i ∈ X, fun q h => P.edge i X q h k

def outgoing (P : Schedule) (X N : Letters) : Grid :=
  ∑ i : Dir, if i ∉ N then
    let Z := insert i X
    let k := N.card
    if i ∉ X then fun q h => P.edge i Z q h k + P.first Z q h k
    else fun q h => P.edge i Z q h k
  else 0

theorem grid_sum (s : Finset Dir) (g : Dir → Grid) (q h : ℕ) :
    (∑ i ∈ s, g i) q h = ∑ i ∈ s, g i q h := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,Pi.add_apply,ih]

theorem incoming_eq (P : Schedule) (X : Letters) (k q h : ℕ) :
    incoming P X k q h = ∑ i ∈ X, P.edge i X q h k := by
  simp only [incoming,grid_sum]

theorem outgoing_eq (P : Schedule) (X N : Letters) (q h : ℕ) :
    outgoing P X N q h =
    ∑ i : Dir, if i ∉ N then P.edge i (insert i X) q h N.card +
      (if i ∉ X then P.first (insert i X) q h N.card else 0) else 0 := by
  simp only [outgoing,grid_sum]
  apply sum_congr rfl
  intro i _
  by_cases hn : i ∈ N <;> by_cases hx : i ∈ X <;> simp [hx,hn]

def balanceFn (P : Schedule) (J : ℕ) (X M : Letters) : ℕ → ℕ → ℕ → ℤ :=
  let N := (profile X M 0 0).absent
  let k := N.card
  let s := X.card
  let gain := incoming P X k
  let send := outgoing P X N
  fun l h =>
    let j := prev J h
    let q := l-1
    let b := send l j
    let v := P.old X l j k
    let r := gain q h + ((l : ℤ)-s) * P.old X q h k +
      (2*(s : ℤ)-l) * P.first X q h k
    fun d => b + ((l : ℤ)-d)*v - r

theorem balanceFn_eq (P : Schedule) (J : ℕ) (X M : Letters) (l h d : ℕ) :
    balanceFn P J X M l h d = balance P J (massAt (profile X M l h) d) := by
  simp only [balanceFn,outgoing_eq,incoming_eq]
  rfl

structure Prepared where
  schedule : Schedule
  fees : List Term
  prefixSum : Table ℤ

def prepare (E : Entry) (C : Packet) : Prepared :=
  ⟨cachedSchedule C, Term.face {0} (C.plan.correction E (support E)) :: C.plan.terms,
    memo 134 (creditAt E.value (E.tangents.length+1))⟩

def budget (E : Entry) (f : Frame) (T : Prepared) : Letters → Letters → ℕ → ℕ → ℕ → ℤ :=
  let P := T.schedule
  let Y := light f
  let L := T.fees
  let gain := T.prefixSum.get
  fun X M =>
    let a := decide (X ⊆ Y)
    let k := (profile X M 0 0).absent.card
    let g := balanceFn P E.height X M
    let extra := vertex E.height E.hi X M L
    fun l h =>
      let ht := max h (if a then E.p+1-l else 0)
      let v := extra l h
      let y := g l h
      fun d =>
        2000000000000*((↑(k+d) : ℤ)*ht) + 2000000*gain (k+d) -
          (E.mass + y d + v)

theorem budget_eq (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (l h d : ℕ) :
    budget E f (prepare E C) X M l h d =
      delta E (support E) (light f) C.plan (profile X M l h) d := by
  simp only [budget,prepare,cached_eq,memo_eq,vertex_eq,balanceFn_eq,decide_eq_true_eq,
    delta,Interval.cost,Entry.interval,Plan.price,charge,term_mass]
  rfl

def quick (E : Entry) (f : Frame) (T : Prepared) : Test :=
  let g := budget E f T
  fun X M =>
    let price := g X M
    fun l h =>
      let D := profile X M l h
      let y := price l h
      decide (0 ≤ y (lowMass D)) && decide (0 ≤ y (highMass D))

theorem quick_eq (E : Entry) (f : Frame) (C : Packet) :
    quick E f (prepare E C) = exactTest E f C.plan := by
  funext X M l h
  simp only [quick,budget_eq,exactTest]

@[noinline] def execute (E : Entry) (f : Frame) (T : Prepared) :=
  sweep E f (quick E f T)

def run (r : Record) : Bool :=
  let E := r.1.1
  let f := r.1.2
  safe E r.2.plan && execute E f (prepare E r.2)

theorem run_eq : run = check := by
  funext r
  simp only [run,execute,quick_eq,check]

theorem six_of_run (h : records.all run = true) : StatementCheck.Plain 6 :=
  six_of_scan (by rwa [run_eq] at h)

end Wilf.Six.Charge.Scan
