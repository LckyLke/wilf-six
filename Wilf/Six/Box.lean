module

public import Wilf.Six.Support

/-!
For any canonical word, all its subwords are canonical. Pairing a
subword with its complement in the word gives a bound on the size
of this box that holds independently of the numerical certificates.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

abbrev Box (z : V5) := (i : Dir) → Fin (z i + 1)

def unpack {z : V5} (x : Box z) : V5 := fun i => x i

def opposite (z : V5) : Box z ≃ Box z where
  toFun x i := (x i).rev
  invFun x i := (x i).rev
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem unpack_add {z : V5} (x : Box z) :
    unpack x + unpack (opposite z x) = z := by
  ext i
  have := (x i).isLt
  change (x i).val + (x i).rev.val = z i
  rw [Fin.val_rev]
  omega

theorem subword_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    {z : V5} (hz : z ∈ A.T) :
    (∏ i, (z i + 1)) * (S.cond + 1 - S.mult) ≤ 2*S.mult*S.left.card := by
  let w (x : Box z) := val (upN σ (unpack x))
  have mem (x : Box z) : unpack x ∈ A.T :=
    A.down hz (fun i => Nat.le_of_lt_succ (x i).isLt)
  have hinj : Function.Injective w := by
    intro x y he
    have e := Can.inj ((hA _).mp (mem x)) ((hA _).mp (mem y)) he
    have ee : unpack x = unpack y := by simpa using congrArg (dnN σ) e
    ext i
    exact congrFun ee i
  have hs : univ.image w ⊆ S.ap := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact S.mem_ap.mpr ((hA _).mp (mem x)).1
  have hd : (∑ x : Box z, S.d (w x)) ≤ S.left.card := by
    apply le_trans _ S.sum_d_le
    rw [← sum_image hinj.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have pair (x : Box z) : S.cond + 1 - S.mult ≤
      S.mult * (S.d (w x) + S.d (w (opposite z x))) := by
    have ee : w x + w (opposite z x) = val (upN σ z) := by
      unfold w
      rw [← S.val_add]
      exact congrArg (fun u => val (upN σ u)) (unpack_add x)
    have hlt := IsAp.lt S ((hA _).mp hz).1
    have hx := (S.d_spec (w x)).1
    have hy := (S.d_spec (w (opposite z x))).1
    rw [mul_add,mul_comm S.mult,mul_comm S.mult]
    omega
  have ht := sum_le_sum (s := (univ : Finset (Box z))) (fun x _ => pair x)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    Equiv.sum_comp (opposite z) (fun x => S.d (w x))] at ht
  have he : Fintype.card (Box z) = ∏ i, (z i + 1) := by
    simp only [Box,Fintype.card_pi,Fintype.card_fin]
  rw [he] at ht
  linarith only [ht,Nat.mul_le_mul_left S.mult hd]

/-- Every length beyond the obligatory first occurrence in a marked
    coordinate costs at least half the box of squarefree subwords. -/
theorem product_lower (z : V5) (I : Finset Dir) (hI : I ⊆ supp z) :
    2^I.card * (len z - I.card + 2) ≤ 2 * ∏ i, (z i + 1) := by
  let a := fun i => if i ∈ I then 1 else 0
  have ha (i : Dir) : a i ≤ z i := by
    unfold a
    split
    next hi => exact mem_supp.mp (hI hi)
    next => exact Nat.zero_le _
  have aux (F : Finset Dir) :
      (∏ i ∈ F, (a i + 1)) * ((∑ i ∈ F, (z i - a i)) + 2) ≤
        2 * ∏ i ∈ F, (z i + 1) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      rw [prod_insert hi,sum_insert hi,prod_insert hi]
      let b := ∑ j ∈ F, (z j - a j)
      have h : (a i + 1)*(z i - a i + b + 2) ≤ (z i + 1)*(b + 2) := by
        have h1 : a i ≤ 1 := by unfold a; split <;> omega
        have h2 := ha i
        nlinarith only [Nat.mul_le_mul_right (z i - a i) h1,
          Nat.mul_le_mul_right b h2,h2,Nat.sub_add_cancel h2,
          congrArg (· * a i) (Nat.sub_add_cancel h2)]
      have hh := Nat.mul_le_mul_right (∏ j ∈ F, (a j + 1)) h
      unfold b at hh
      linarith only [hh,Nat.mul_le_mul_left (z i+1) ih]
  have hp : (∏ i, (a i + 1)) = 2^I.card := by
    rw [← prod_subset (subset_univ I) (f := fun i => a i + 1)
      (by intro i _ hi; simp [a,hi])]
    rw [prod_congr rfl (g := fun _ => 2) (by intro i hi; simp [a,hi]),prod_const]
  have hs : (∑ i, (z i - a i)) = len z - I.card := by
    rw [sum_tsub_distrib univ (fun i _ => ha i)]
    simp [a,len]
  have h := aux univ
  rwa [hp,hs] at h

private theorem scale (m c L B D v : ℕ) (hm : 0 < m) (hv : 2 ≤ v)
    (hvc : v*m ≤ c+m) (hw : 6*L < c)
    (hs : D ≤ 2*B) (hb : B*(c+1-m) ≤ 2*m*L) :
    6*D*(v-2) < 4*m*(v-1) := by
  have hc : 0 < c := by omega
  have hmc : m ≤ c := by have := Nat.mul_le_mul_right m hv; omega
  have h1 : (v-2)*c ≤ (c+1-m)*(v-1) := by
    have e1 : v-2+2 = v := Nat.sub_add_cancel hv
    have e2 : v-1+1 = v := Nat.sub_add_cancel (by omega)
    have e3 : c+1-m+m = c+1 := Nat.sub_add_cancel (by omega)
    nlinarith only [hvc,hv,congrArg (· * c) e1,congrArg ((c+1-m) * ·) e2,
      congrArg (· * v) e3,e3, hmc]
  have h2 : D*(c+1-m) ≤ 4*m*L := by
    linarith only [Nat.mul_le_mul_right (c+1-m) hs,hb]
  apply lt_of_mul_lt_mul_right _ hc.le
  have hp : 0 < 4*m*(v-1) := by have ht : 0 < v-1 := by omega
                                exact Nat.mul_pos (Nat.mul_pos (by decide) hm) ht
  linarith only [Nat.mul_le_mul_left (6*D) h1, Nat.mul_le_mul_right (6*(v-1)) h2,
    Nat.mul_lt_mul_of_pos_left hw hp]

theorem profile_restriction (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hw : ¬ S.WilfIneq) {u : V5} (hu : u ∈ A.T) :
    let v := len u + A.ht u
    let s := suppSize u
    2 ≤ v → 6 * (2^s * (v-s+2)) * (v-2) < 4*S.mult*(v-1) := by
  dsimp only
  intro hv
  obtain ⟨z,hz,huz,he⟩ := A.exists_ht hu
  rw [sum_tsub_distrib univ (fun i _ => huz i)] at he
  have hle : len u ≤ len z := sum_le_sum fun i _ => huz i
  have heq : len u + A.ht u = len z := by
    change len z - len u = _ at he
    omega
  rw [heq] at hv ⊢
  have hbox := subword_bound hA hz
  have hsub : supp u ⊆ supp z := fun i hi => mem_supp.mpr ((mem_supp.mp hi).trans_le (huz i))
  have hs := product_lower z (supp u) hsub
  rw [size_supp] at hs
  have hwt : len z * S.mult ≤ StairN.wt (fun i => (σ i).val) z := by
    rw [len,sum_mul]
    exact sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.le_of_succ_le (stairN_wt_gt σ i)))
  rw [WilfIneq,card_gen_eq σ,not_le] at hw
  exact scale _ _ _ _ _ _ S.mult_pos hv (hwt.trans
    ((stairN_wt_le hA hz).trans (Nat.sub_le _ _))) hw hs hbox

/-- Upper bounds for length plus extension height, ordered by support size. -/
def capTable (m s : ℕ) : ℕ :=
  if m ≤ 163 then (if s = 1 then 54 else if s = 2 then 28 else 15)
  else if s = 1 then 101 else if s = 2 then 51 else if s = 3 then 27 else 15

private theorem numeric_cap (s m v : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 4) (hm : m ≤ 304)
    (h : 2 ≤ v → 6 * (2^s * (v-s+2)) * (v-2) < 4*m*(v-1)) :
    v ≤ capTable m s := by
  by_contra hn
  have hx : 15 ≤ capTable m s := by unfold capTable; split_ifs <;> omega
  specialize h (by omega)
  obtain ⟨x,he⟩ : ∃ x, v = x + (capTable m s + 1) := ⟨v-(capTable m s + 1),by omega⟩
  have hh : ∀ M, m ≤ M → 6 * (2^s * (v-s+2)) * (v-2) < 4*M*(v-1) := by
    intro M hM
    exact h.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM))
  by_cases hm' : m ≤ 163
  · have hb := hh 163 hm'
    rw [he] at hb
    interval_cases s <;> simp +arith [capTable,hm'] at hb <;>
      nlinarith only [hb,Nat.zero_le x,Nat.zero_le (x*x)]
  · have hb := hh 304 hm
    rw [he] at hb
    interval_cases s <;> simp +arith [capTable,hm'] at hb <;>
      nlinarith only [hb,Nat.zero_le x,Nat.zero_le (x*x)]

theorem profile_cap (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hw : ¬ S.WilfIneq) (hm : S.mult ≤ 304) (hs : Bounded A 4)
    {u : V5} (hu : u ∈ pts A) :
    len u + A.ht u ≤ capTable S.mult (suppSize u) :=
  numeric_cap _ _ _ (size_pos (mem_erase.mp hu).1) (hs _ (mem_erase.mp hu).2) hm
    (profile_restriction hA hw (mem_erase.mp hu).2)

end Wilf.Six
