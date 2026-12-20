module

public import Wilf.Six.Charge.Sound

/-! Recover the original scalar Boolean from the packed reductions.
This also checks the comparison on profiles that need not occur in a
semigroup. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan Lanes Orbits Sumset

variable {E : Entry} {f : Frame} {C : Packet} {X M : Letters} {l h : ℕ}

theorem exact_at (hr : ((E,f),C) ∈ records) (hd : Done ((E,f),C))
    (hx : X ∈ support E) (ha : added X M ⊆ links (support E) X)
    (hh : h ≤ E.height) (hs : X.card ≤ l) (hn : l+h ≤ f.cap X.card)
    (hag : admits E f X M l h) :
    exactTest E f C.plan X M l h = true := by
  have hblock := hd.atBlock (j := mask X / 4) (by have := mask_lt X; omega)
  have he := loop_ok hblock (i := mask X) (by omega) (by omega)
  change inspect ((E,f),C) (mask X) = true at he
  simp only [inspect,letters_mask,hx,decide_true,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Nat.ble_eq] at he
  have ht := loop_ok he.2 (i := mask M) (by omega) (mask_lt M)
  simp only [letters_mask,ha,decide_true,Bool.not_true,Bool.false_or,probe_eq] at ht
  have ho := Frame.fields (linked_ok (linked_of_record hr))
  have hj : E.height = 5 := ho.2.1
  have hp : E.p ≤ 4 := ho.2.2.2.1
  have first (i : ℕ) (hl : i ≤ 17) (hs' : X.card ≤ i) (hn' : i+h ≤ f.cap X.card)
      (hg : admits E f X M i h) : exactTest E f C.plan X M i h = true := by
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hs'
    have hy : y < 17 := by have := he.1; omega
    exact test_ok hr he.1 ht hy (by omega) hn' hg
  by_cases hl : l ≤ 17
  · exact first l hl hs hn hag
  have hu : X.card < 17 := lt_of_le_of_lt (card_le X) (by decide)
  have hb := first 17 le_rfl hu.le (by omega) (shorten hag (by omega) hu (by omega))
  simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq] at hb ⊢
  have ho' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable_all _ hr)
  have hv := stationary hp ho'.1 (positive_ok _ _ _ ho'.2)
  obtain ⟨hv',heq,hz⟩ := hv _ hx _ ha _ hh l (by omega) hag
  let k := (Scan.profile X M 0 0).absent.card
  have h5 : k ≤ 5 := card_le _
  have hprev : prev E.height h ≤ h := by unfold prev; split <;> omega
  have hv0 := hz.trans ((C.plan.sound E.height).old X 17 _ _ _ _
      (Nat.zero_le _) (hprev.trans hh) h5 le_rfl)
  have hu' : C.plan.schedule.old X 17 (prev E.height h) k ≤
      C.plan.schedule.old X (17-1) h k := by
    rw [heq]
    exact (C.plan.sound E.height).old _ _ _ _ _ _ hprev hh le_rfl h5
  have hhigh : lowMass (Scan.profile X M l h) ≤ highMass (Scan.profile X M l h) := by
    have hm (s t : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ l) :
        (if t = s then l else t) ≤ (if t = 0 then 0 else l-s+t) := by
      split_ifs <;> omega
    exact hm X.card (X ∩ M).card he.1 hs
  have hp' : E.p < 17 := by omega
  have hl' : 17 ≤ l := by omega
  exact ⟨hb.1.trans (tail_le hp' hl' hv' hu' hv0 le_rfl),
    hb.1.trans (tail_le hp' hl' hv' hu' hv0 hhigh)⟩

theorem loop_of {a n : ℕ} {g : ℕ → Bool} (hg : ∀ i, a ≤ i → i < a+n → g i = true) :
    loop a n g = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,Bool.and_eq_true]
    exact ⟨hg _ (by omega) (by omega),ih fun i hi hu => hg i hi (by omega)⟩

theorem scalar (r : Record) (hm : r ∈ records) (hd : Done r) : Scan.check r = true := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp normal_all _ hm)).1,?_⟩
  apply loop_of
  intro x _ _
  by_cases hx : letters x ∈ support E
  case neg => simp only [hx,decide_false,Bool.not_false,Bool.true_or]
  simp only [hx,decide_true,Bool.not_true,Bool.false_or]
  apply loop_of
  intro m _ _
  by_cases ha : added (letters x) (letters m) ⊆ links (support E) (letters x)
  case neg => simp only [ha,decide_false,Bool.not_false,Bool.true_or]
  simp only [ha,decide_true,Bool.not_true,Bool.false_or]
  apply loop_of
  intro h _ hh
  apply loop_of
  intro l hs _
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases hc : l+h ≤ f.cap (letters x).card
  · by_cases hg : admits E f (letters x) (letters m) l h
    · exact .inr (exact_at hm hd hx ha (by omega) hs hc hg)
    exact .inl (.inr hg)
  exact .inl (.inl (Bool.eq_false_iff.mpr (fun h => hc (Nat.ble_eq.mp h))))

theorem all_scalar_of (h : ∀ r ∈ records, Done r) : records.all Scan.check = true :=
  List.all_eq_true.mpr fun r hr => scalar r hr (h r hr)

end Wilf.Six.Charge.Grid
