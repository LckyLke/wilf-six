module

public import Wilf.Six.Charge.Scan

/-! Evaluation hints for the finite check. A lookup outside an array
falls back to the defining function. Every cached function is proved
equal to its uncached counterpart, also outside the scanning range. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits

structure Table (α : Type) where
  values : Array α
  fallback : ℕ → α

def Table.get {α : Type} (t : Table α) (k : ℕ) :=
  if h : k < t.values.size then t.values[k] else t.fallback k

def memo {α : Type} (n : ℕ) (g : ℕ → α) : Table α :=
  ⟨Array.ofFn (fun i : Fin n => g i.val),g⟩

@[simp] theorem memo_eq {α : Type} (n : ℕ) (g : ℕ → α) : (memo n g).get = g := by
  funext k
  dsimp only [Table.get,memo]
  split <;> simp

theorem read_tail (q z n : ℕ) : Packet.read (min q 16) z n = Packet.read q z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Packet.read,Packet.read,ih]
    have hl : z &&& 15 ≤ 15 := Nat.and_le_right
    have hh : (z &&& 15 = 0 ∨ z &&& 15 = min q 16) ↔
        (z &&& 15 = 0 ∨ z &&& 15 = q) := by omega
    simp only [Packet.add,hh]

abbrev PriceTable := Table (Table (Table (ℤ × List Jump)))

def rates (C : Packet) : PriceTable :=
  memo 32 fun x => memo 7 fun i =>
    let z := C.code x i
    memo 17 fun q => Packet.read q (z >>> 8) (z &&& 255)

def lookup (A : PriceTable) (x i q : ℕ) :=
  ((A.get x).get i).get (min q 16)

theorem rates_eq (C : Packet) (x i q : ℕ) :
    lookup (rates C) x i q = C.cell x i q := by
  simp only [lookup,rates,memo_eq,read_tail,Packet.cell]

@[noinline] def fromRates (A : PriceTable) : Schedule :=
  ⟨fun i X q => eval (lookup A (mask X) i.val q),
   fun X q => eval (lookup A (mask X) 5 q),
   fun X q => steps (lookup A (mask X) 6 q).2⟩

def cachedSchedule (C : Packet) := fromRates (rates C)

theorem cached_eq (C : Packet) : cachedSchedule C = C.plan.schedule := by
  simp only [cachedSchedule,fromRates,rates_eq]
  rfl

def extraTerm (J b : ℕ) (X M : Letters) (t : Term) : ℕ → ℕ → ℤ :=
  match t with
  | .face Z w => if X = Z then fun l _ => if l = Z.card then w else 0 else fun _ _ => 0
  | .rise q j w =>
      let s := X.card
      if q = 0 ∨ J < j+1 then fun _ _ => 0 else fun l h =>
        w * ((if l = q+1 ∧ j ≤ h then (s : ℤ) else 0) -
          (if l = q ∧ j+1 ≤ h then 1 else 0))
  | .short w => if b ≤ 56 then fun l _ => if l ≤ 3 then -(w : ℤ) else 0 else fun _ _ => 0
  | t =>
      let c := Term.charge J b (profile X M 0 0) t
      fun _ _ => c

theorem extraTerm_eq (J b : ℕ) (X M : Letters) (t : Term) (l h : ℕ) :
    extraTerm J b X M t l h = Term.charge J b (profile X M l h) t := by
  cases t with
  | face Z w => by_cases he : X = Z <;> simp [extraTerm,Term.charge,profile,he]
  | rise q j w => by_cases hr : q = 0 ∨ J < j+1 <;>
      simp only [extraTerm,Term.charge,profile,hr,↓reduceIte]; rfl
  | short w => by_cases hb : b ≤ 56 <;> simp [extraTerm,Term.charge,profile,hb]
  | plane | rank => rfl

def vertex (J b : ℕ) (X M : Letters) (L : List Term) : ℕ → ℕ → ℤ :=
  let fs := L.map (extraTerm J b X M)
  fun l h => (fs.map (fun g => g l h)).sum

theorem vertex_eq (J b : ℕ) (X M : Letters) (L : List Term) (l h : ℕ) :
    vertex J b X M L l h = Term.total J b L (profile X M l h) := by
  simp [vertex,Term.total,List.map_map,Function.comp_def,extraTerm_eq]

end Wilf.Six.Charge.Scan
