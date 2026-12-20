module

public import Wilf.Six.Charge.Tail
public import Wilf.Six.Charge.Magnitude

/-! Structural checks for constancy of the prices past length 16. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits

variable {E : Entry} {f : Frame} {C : Packet} {X M : Letters} {l h : ℕ}

theorem cell_end (C : Packet) (x i q : ℕ) (hq : 16 ≤ q) :
    C.cell x i q = C.cell x i 16 := by
  unfold Packet.cell
  rw [← read_tail q, min_eq_right hq]

theorem edge_end (C : Packet) (q : ℕ) (hq : 16 ≤ q) (i : Dir) (Z : Letters) :
    C.plan.schedule.edge i Z q = C.plan.schedule.edge i Z 16 := by
  simp only [Plan.schedule,Packet.plan,cell_end C _ _ q hq]

theorem old_end (C : Packet) (q : ℕ) (hq : 16 ≤ q) (Z : Letters) :
    C.plan.schedule.old Z q = C.plan.schedule.old Z 16 := by
  simp only [Plan.schedule,Packet.plan,cell_end C _ _ q hq]

theorem first_end (C : Packet) (q : ℕ) (hq : 16 ≤ q) (Z : Letters) :
    C.plan.schedule.first Z q = C.plan.schedule.first Z 16 := by
  simp only [Plan.schedule,Packet.plan,cell_end C _ _ q hq]

def early : Term → Bool
  | .rise q _ _ => Nat.ble q 15
  | _ => true

theorem charge_end (t : Term) (he : early t = true) (J b : ℕ)
    (hl : 17 ≤ l) :
    Term.charge J b (profile X M l h) t = Term.charge J b (profile X M 17 h) t := by
  have hx := Lanes.card_le X
  cases t with
  | rise q j w =>
    have := Nat.ble_eq.mp he
    simp [Term.charge,profile,show l ≠ q+1 by omega,show 17 ≠ q+1 by omega,
      show l ≠ q by omega,show 17 ≠ q by omega]
  | face Z w =>
    have := Lanes.card_le Z
    simp [Term.charge,profile,show l ≠ Z.card by omega,show 17 ≠ Z.card by omega]
  | short => simp [Term.charge,profile,show ¬ l ≤ 3 by omega]
  | rank | plane => rfl

theorem vertex_end {L : List Term} (he : L.all early = true) (J b : ℕ)
    (hl : 17 ≤ l) : vertex J b X M L l h = vertex J b X M L 17 h := by
  rw [vertex_eq,vertex_eq,Term.total,Term.total]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact charge_end t (List.all_eq_true.mp he t ht) _ _ hl

def steady (C : Packet) :=
  C.plan.terms.all early &&
    Sumset.loop 0 32 (fun x => (C.cell x 6 16).2.isEmpty)

theorem steady_end (ho : steady C = true) (hl : 17 ≤ l) :
    stableAt E (prepare E C) X M h 17 l := by
  have h0 := Bool.and_eq_true_iff.mp ho
  have h1 : C.plan.schedule.first X 16 = fun _ _ => 0 := by
    have hh := Sumset.loop_ok h0.2 (i := mask X) (by omega) (mask_lt X)
    have he := List.isEmpty_iff.mp hh
    simp only [Plan.schedule,Packet.plan,he]
    rfl
  simp only [stableAt,prepare,cached_eq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [incoming_eq,incoming_eq]
    apply sum_congr rfl
    intro i hi
    rw [edge_end C (l-1) (by omega)]
  · rw [outgoing_eq,outgoing_eq]
    apply sum_congr rfl
    intro i hi
    rw [edge_end C l (by omega),edge_end C 17 (by decide),first_end C l (by omega),
      first_end C 17 (by decide)]
  · rw [old_end C l (by omega),old_end C 17 (by decide)]
  · rw [old_end C (l-1) (by omega)]
  · rw [first_end C (l-1) (by omega),h1]
  · exact congrFun (congrFun h1 _) _
  · apply vertex_end _ _ _ hl
    exact Bool.and_eq_true_iff.mpr ⟨rfl,h0.1⟩

def Active (f : Frame) (X : Letters) := f.choice.mask = 32 ∨ ¬ X ⊆ univ \ light f

theorem active (ha : admits E f X M l h) (hl : E.p < l) : Active f X := by
  refine or_iff_not_imp_left.mpr fun hn hx => ?_
  have ht := (ha.2.2 hn).1 (by simp [leastBig,hx,hl.le])
  exact hl.ne ht.1.symm

def Positive (E : Entry) (f : Frame) (C : Packet) :=
  ∀ X ∈ support E, Active f X → 0 ≤ C.plan.schedule.old X 16 0 5

theorem stationary (hp : E.p ≤ 4) (ho : steady C = true) (hv : Positive E f C) :
    Stationary E f C 17 := by
  intro X hx M _ h _ l hl ha
  refine ⟨steady_end ho hl,old_end C 17 (by decide) X,?_⟩
  rw [old_end C 17 (by decide)]
  exact hv X hx (active ha (by omega))

end Wilf.Six.Charge.Scan
