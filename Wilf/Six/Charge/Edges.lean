module

public import Wilf.Six.Prices

/-!
A single transport bound for signed edge prices. The first charge may
depend on the actual letter. Each occurrence of the letter already
present at the source adds the second charge. A new letter adds the
third, nonnegative charge. Summing at the target requires only the
length and support size of the word.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open R29

abbrev Letters := Finset Dir
abbrev Rate := Letters → ℕ → ℕ → ℕ → ℤ

structure Schedule where
  edge : Dir → Rate
  old : Rate
  first : Rate

def Ordered (f : Rate) (J : ℕ) : Prop :=
  ∀ Z q a b k t, a ≤ b → b ≤ J → k ≤ t → t ≤ 5 → f Z q a t ≤ f Z q b k

structure Sound (P : Schedule) (J : ℕ) : Prop where
  edge : ∀ i, Ordered (P.edge i) J
  old : Ordered P.old J
  first : Ordered P.first J
  pos : ∀ Z q h k, 0 ≤ P.first Z q h k

def prev (J h : ℕ) := if h = J then J else h-1

def send (P : Schedule) (J : ℕ) (D : Data5) : ℤ :=
  (∑ i, if i ∉ D.absent then
    P.edge i (insert i D.X) D.length (prev J D.height) D.absent.card +
    (if i ∉ D.X then P.first (insert i D.X) D.length (prev J D.height) D.absent.card else 0)
    else 0) +
  ((D.length : ℤ) - D.mass)*P.old D.X D.length (prev J D.height) D.absent.card

def receive (P : Schedule) (D : Data5) : ℤ :=
  (∑ i ∈ D.X, P.edge i D.X (D.length-1) D.height D.absent.card) +
  ((D.length : ℤ) - D.X.card) * P.old D.X (D.length-1) D.height D.absent.card +
  (2*(D.X.card : ℤ) - D.length) * P.first D.X (D.length-1) D.height D.absent.card

def balance (P : Schedule) (J : ℕ) (D : Data5) := send P J D - receive P D

def start (P : Schedule) (J : ℕ) :=
  ∑ i, (P.edge i {i} 0 J 0 + P.first {i} 0 J 0)

def atWord (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :=
  renameData e (extract A J u)

@[simp] theorem word_X (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :
    (atWord A J e u).X = renameSet e (supp u) := rfl
@[simp] theorem word_len (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :
    (atWord A J e u).length = len u := rfl
@[simp] theorem word_height (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :
    (atWord A J e u).height = min J (A.ht u) := rfl
@[simp] theorem word_mass (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :
    (atWord A J e u).mass = massD A u := rfl
@[simp] theorem word_absent (A : Stair5) (J : ℕ) (e : Relabel) (u : V5) :
    (atWord A J e u).absent = renameSet e (miss A u) := by
  rw [atWord,rename_absent,extract_absent]

def atTarget (P : Schedule) (J : ℕ) (A : Stair5) (e : Relabel) (v : V5) (i : Dir) :=
  let Z := renameSet e (supp v)
  let q := len v - 1
  let h := min J (A.ht v)
  let k := (miss A v).card
  P.edge (e i) Z q h k + ((v i : ℤ)-1)*P.old Z q h k +
    (if v i = 1 then 1 else 0) * P.first Z q h k

def atSource (P : Schedule) (J : ℕ) (A : Stair5) (e : Relabel) (u : V5) (i : Dir) :=
  let Z := insert (e i) (renameSet e (supp u))
  let q := len u
  let h := prev J (min J (A.ht u))
  let k := (miss A u).card
  P.edge (e i) Z q h k + (u i : ℤ)*P.old Z q h k +
    (if u i = 0 then 1 else 0) * P.first Z q h k

variable {P : Schedule} {J : ℕ} {A : Stair5} {u : V5} {i : Dir}

theorem cap_mono (hu : addLetter u i ∈ A.T) (J : ℕ) :
    min J (A.ht (addLetter u i)) ≤ prev J (min J (A.ht u)) := by
  have := ht_step A hu
  unfold prev
  split <;> omega

theorem step (h : Sound P J) (e : Relabel) (hu : addLetter u i ∈ A.T) :
    atTarget P J A e (addLetter u i) i ≤ atSource P J A e u i := by
  have he : renameSet e (supp (addLetter u i)) = insert (e i) (renameSet e (supp u)) := by
    rw [supp_add,renameSet,renameSet,map_insert]
    rfl
  have hv : addLetter u i i = u i + 1 := Function.update_self _ _ _
  have bound (f : Rate) (hf : Ordered f J) (Z : Letters) :
      f Z (len u) (min J (A.ht (addLetter u i))) (miss A (addLetter u i)).card ≤
      f Z (len u) (prev J (min J (A.ht u))) (miss A u).card := by
    refine hf _ _ _ _ _ _ (cap_mono hu _) ?_ (card_le_card (miss_increases A u i)) ?_
    · unfold prev
      split <;> omega
    · simpa using card_le_univ (miss A (addLetter u i))
  simp only [atTarget,atSource,len_add,Nat.add_sub_cancel,he,hv,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,Nat.succ_inj]
  exact add_le_add (add_le_add (bound _ (h.edge _) _)
    (mul_le_mul_of_nonneg_left (bound _ h.old _) (by positivity)))
    (mul_le_mul_of_nonneg_left (bound _ h.first _) (by split <;> norm_num))

theorem receive_le (h : Sound P J) (e : Relabel) (A : Stair5) (v : V5) :
    receive P (atWord A J e v) ≤
      ∑ i, if 0 < v i then atTarget P J A e v i else 0 := by
  have hn : 2*(suppSize v : ℤ) - len v ≤
      ∑ i ∈ supp v, if v i = 1 then (1:ℤ) else 0 := by
    rw [← size_supp,← len_supp,Nat.cast_sum]
    have hc : 2*((supp v).card : ℤ) = ∑ _i ∈ supp v, (2:ℤ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [hc,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have := mem_supp.mp hi
    split <;> omega
  rw [← sum_filter]
  change _ ≤ ∑ i ∈ supp v, atTarget P J A e v i
  simp only [receive,word_X,word_len,word_height,word_absent,rename_card,size_supp,
    atTarget,sum_add_distrib,← sum_mul,sum_sub_distrib,← Nat.cast_sum,len_supp,
    sum_const,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hn (h.pos _ _ _ _))
  rw [renameSet,sum_map]
  exact le_rfl

theorem send_eq (P : Schedule) (J : ℕ) (A : Stair5) (e : Relabel) (u : V5) :
    send P J (atWord A J e u) =
      ∑ i, if addLetter u i ∈ A.T then atSource P J A e u i else 0 := by
  simp only [send,word_X,word_len,word_height,word_mass,word_absent,rename_card]
  rw [← Equiv.sum_comp e,← outgoing_mass, sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [rename_mem,mem_supp,mem_miss,not_not,atSource]
  by_cases hv : addLetter u i ∈ A.T
  · by_cases hi : 0 < u i
    · rw [insert_eq_of_mem ((rename_mem e _ _).mpr (mem_supp.mpr hi))]
      simp [hv,hi,hi.ne']
    · simp [hv,show u i = 0 by omega]
  · simp [hv]

theorem origin (h : Sound P J) (A : Stair5) (e : Relabel) :
    balance P J (atWord A J e 0) ≤ start P J := by
  have hz : (atWord A J e 0).X = ∅ := by simp [renameSet,supp]
  have hp : prev J (min J (A.ht 0)) ≤ J := by unfold prev; split <;> omega
  simp only [balance,send,receive,hz,word_len,word_mass,word_absent,word_height,miss_zero,
    mass_zero,len_zero,renameSet,map_empty,notMem_empty,not_false_eq_true,↓reduceIte,
    card_empty,Nat.cast_zero,sub_zero,zero_mul,add_zero,sum_empty,insert_empty_eq,mul_zero]
  exact sum_le_sum fun i _ => add_le_add (h.edge i {i} 0 _ _ 0 0 hp le_rfl le_rfl (by decide))
    (h.first {i} 0 _ _ 0 0 hp le_rfl le_rfl (by decide))

theorem balance_bound (h : Sound P J) (A : Stair5) (e : Relabel) :
    -start P J ≤ ∑ u ∈ pts A, balance P J (atWord A J e u) := by
  have he : (∑ u ∈ A.T, receive P (atWord A J e u)) ≤
      ∑ u ∈ A.T, send P J (atWord A J e u) := by
    refine (sum_le_sum (fun v _ => receive_le h e A v)).trans ?_
    simp only [send_eq]
    rw [sum_comm,sum_comm (s := A.T)]
    refine sum_le_sum fun i _ => ?_
    rw [← reindex A i (fun v => atTarget P J A e v i)]
    refine sum_le_sum fun u _ => ?_
    split
    next hu => exact step h e hu
    next => exact le_rfl
  rw [← sub_nonneg,← sum_sub_distrib,← sum_erase_add _ _ A.zero] at he
  have hz := origin h A e
  unfold balance at hz ⊢
  unfold pts
  linarith only [he,hz]

end Wilf.Six.Charge
