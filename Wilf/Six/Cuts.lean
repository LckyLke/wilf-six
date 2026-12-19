module

public import Wilf.Six.Lines

/-! Edges with cuts on both the height and the number of missing
directions. The incoming charges count edges, old occurrences or
first occurrences of letters. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

theorem has_successor (A : Stair5) {u : V5} (hu : u ∈ A.T) (h : 0 < A.ht u) :
    ∃ i, addLetter u i ∈ A.T ∧ A.ht u ≤ A.ht (addLetter u i) + 1 := by
  obtain ⟨v,hv,hle,he⟩ := A.exists_ht hu
  have hn : v ≠ u := by rintro rfl; simp at he; omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh : u i < v i := (hle i).lt_of_ne (Ne.symm hi)
  have hext : addLetter u i ≤ v := by
    intro j
    by_cases hj : j = i
    · simpa [addLetter,hj] using Nat.succ_le_of_lt hh
    · simpa [addLetter,hj] using hle j
  refine ⟨i,A.down hv hext,?_⟩
  have h' := A.le_ht hv hext
  rw [sum_tsub_distrib univ (fun j _ => hle j)] at he
  rw [sum_tsub_distrib univ (fun j _ => hext j)] at h'
  change len v - len u = _ at he
  change len v - len (addLetter u i) ≤ _ at h'
  rw [len_add] at h'
  omega

theorem rise (A : Stair5) (q j : ℕ) :
    #(A.T.filter (fun u => len u = q ∧ j+1 ≤ A.ht u)) ≤
      ∑ v ∈ A.T.filter (fun v => len v = q+1 ∧ j ≤ A.ht v), suppSize v := by
  rw [card_filter]
  change _ ≤ ∑ v ∈ A.T.filter (fun v => len v = q+1 ∧ j ≤ A.ht v), total false v
  rw [← edge_eq]
  refine sum_le_sum fun u hu => ?_
  split
  next h =>
    obtain ⟨i,hi,h'⟩ := has_successor A hu (by omega)
    have hq : len (addLetter u i) = q+1 := by rw [len_add,h.1]
    have hj : j ≤ A.ht (addLetter u i) := by omega
    unfold outgoing
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [hi,hq,hj,contribution]
  next => exact Nat.zero_le _

def arrivals (g : V5 → Dir → ℕ) (v : V5) :=
  ∑ i, if 0 < v i then g v i else 0

def departures (A : Stair5) (g : V5 → Dir → ℕ) (F : V5 → Prop)
    [DecidablePred F] (u : V5) :=
  ∑ i, if addLetter u i ∈ A.T ∧ F (addLetter u i) then g (addLetter u i) i else 0

theorem transport (A : Stair5) (g : V5 → Dir → ℕ) (F : V5 → Prop) [DecidablePred F]
    (q a j : ℕ) :
    (∑ v ∈ A.T.filter (fun v => F v ∧ len v = q+1 ∧ #(miss A v) ≤ a ∧ j ≤ A.ht v),
      arrivals g v) ≤
    ∑ u ∈ A.T.filter (fun u => len u = q ∧ #(miss A u) ≤ a ∧ j+1 ≤ A.ht u),
      departures A g F u := by
  let G (v : V5) := F v ∧ len v = q+1 ∧ #(miss A v) ≤ a ∧ j ≤ A.ht v
  let P (u : V5) := len u = q ∧ #(miss A u) ≤ a ∧ j+1 ≤ A.ht u
  let : DecidablePred G := fun v => by unfold G; infer_instance
  let : DecidablePred P := fun u => by unfold P; infer_instance
  unfold arrivals departures
  rw [sum_comm,sum_comm (s := A.T.filter P)]
  refine sum_le_sum fun i _ => ?_
  have h := reindex A i (fun v => if G v then g v i else 0)
  rw [sum_filter,sum_filter]
  refine le_trans (le_of_eq (Eq.trans ?_ h.symm)) ?_
  · refine sum_congr rfl fun v _ => ?_
    change (if G v then _ else _) = _
    split_ifs <;> rfl
  · refine sum_le_sum fun u _ => ?_
    by_cases he : addLetter u i ∈ A.T
    · by_cases hg : G (addLetter u i)
      · have ⟨hf,hl,ha,hj⟩ := hg
        have hle := card_le_card (miss_increases A u i)
        have hht := ht_step A he
        rw [len_add] at hl
        have hp : P u := by unfold P; omega
        simp only [he,hg,↓reduceIte,hf,and_self]
        rw [ite_eq_left hp]
      · simp only [he,↓reduceIte,ite_eq_right hg]
        exact Nat.zero_le _
    · simp [he]

theorem arrival_count (v : V5) : arrivals (fun _ _ => 1) v = suppSize v := by
  simp [arrivals,suppSize]

theorem arrival_old (v : V5) :
    arrivals (fun w i => w i - 1) v + suppSize v = len v := by
  rw [arrivals,suppSize,card_filter,← sum_add_distrib,len]
  refine sum_congr rfl fun i _ => ?_
  split <;> omega

theorem arrival_new (v : V5) :
    2*suppSize v ≤ arrivals (fun w i => if w i = 1 then 1 else 0) v + len v := by
  rw [arrivals,suppSize,card_filter,len,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> omega

end Wilf.Six
