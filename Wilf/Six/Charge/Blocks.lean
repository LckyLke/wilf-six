module

public import Wilf.Six.Charge.Scan

/-! Independent kernel reductions for blocks of missing sets. Splitting
the reductions lets the kernel release its temporary expressions between
blocks. Each block contains four of the 32 possible missing sets. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits Sumset

def block (r : Record) (x b : ℕ) : Bool :=
  let E := r.1.1
  let f := r.1.2
  let U := support E
  let X := letters x
  let s := X.card
  let n := f.cap s
  let a := links U X
  loop (4*b) 4 fun m =>
    let M := letters m
    !(decide (added X M ⊆ a)) ||
      loop 0 (E.height+1) fun h =>
        loop s (n+1-s) fun l =>
          !(Nat.ble (l+h) n) || !(decide (admits E f X M l h)) ||
            exactTest E f r.2.plan X M l h

theorem loop_complete {n : ℕ} {g : ℕ → Bool} (h : ∀ i < n, g i = true) :
    loop 0 n g = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,Bool.and_eq_true]
    exact ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

theorem of_blocks {r : Record} (hs : safe r.1.1 r.2.plan = true)
    (h : ∀ x < 32, letters x ∈ support r.1.1 → ∀ b < 8, block r x b = true) :
    check r = true := by
  simp only [check,hs,Bool.true_and]
  apply loop_complete
  intro x hx
  by_cases hm : letters x ∈ support r.1.1
  · simp only [hm,decide_true,Bool.not_true,Bool.false_or]
    apply loop_complete
    intro m hu
    exact loop_ok (h x hx hm (m/4) (by omega)) (i := m) (by omega) (by omega)
  simp only [hm,decide_false,Bool.not_false,Bool.true_or]

def firstRecord : Record := ((sheet0[0],frames0[0]),packets0[0])

theorem first_support :
    ∀ x : Fin 32, letters x ∈ support firstRecord.1.1 →
      x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 8 ∨ x.val = 12 ∨
      x.val = 16 ∨ x.val = 20 ∨ x.val = 24 ∨ x.val = 28 := by
  decide +kernel

theorem eight {g : ℕ → Bool}
    (h0 : g 0 = true) (h1 : g 1 = true)
    (h2 : g 2 = true) (h3 : g 3 = true)
    (h4 : g 4 = true) (h5 : g 5 = true)
    (h6 : g 6 = true) (h7 : g 7 = true) :
    ∀ b < 8, g b = true := by
  intro b hb
  interval_cases b <;> assumption

end Wilf.Six.Charge.Scan
