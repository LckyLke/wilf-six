module

public import Wilf.Six.Orbits.Data
public import Wilf.Six.Sumset.Sound

/-!
Each validated row describes a permutation on letters and its induced
action on the 32 subsets. No property of the hash function is assumed.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Orbits
open Sumset

variable {F : Family} {r v w : ℕ}

theorem valid_perm (h : validAction r = true) :
    ∃ e : Relabel, ∀ x < 32,
      destination r x < 32 ∧ renameSet e (letters x) = letters (destination r x) := by
  rw [validAction,Bool.and_eq_true] at h
  have hh (i : Dir) := loop_ok h.1 (i := i.val) (by omega) i.isLt
  simp only [Bool.and_eq_true,Nat.blt_eq] at hh
  let f : Dir → Dir := fun i => ⟨direction r i.val,(hh i).1⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hc := loop_ok (hh i).2 (i := j.val) (by omega) j.isLt
    have hx : direction r i.val = direction r j.val := congrArg Fin.val he
    exact Fin.ext (by simpa [hx] using hc)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩)
  refine ⟨e,fun x hx => ?_⟩
  have ha := loop_ok h.2 (i := x) (by omega) hx
  simp only [Bool.and_eq_true,Nat.blt_eq] at ha
  refine ⟨ha.1,?_⟩
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [rename_mem]
  have hb := loop_ok ha.2 (i := j.val) (by omega) j.isLt
  simp only [letters,mem_filter,mem_univ,true_and]
  change x.testBit j.val = true ↔ (destination r x).testBit (direction r j.val) = true
  rw [beq_iff_eq.mp hb]

theorem transport_code (hf : Represents F v) (hr : validAction r = true)
    (ht : matchesAll v r w = true) :
    ∃ e : Relabel, Represents (renameFamily e F) w := by
  obtain ⟨e,he⟩ := valid_perm hr
  refine ⟨e,fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := letter_exists (renameSet e.symm (letters j))
  have hs : renameSet e (letters i) = letters j := by
    rw [hi]
    ext x
    simp [renameSet,mem_map_equiv]
  have h := he i i.isLt
  have hh : destination r i = j := congrArg Fin.val
    (letter_injective ⟨_,h.1⟩ ⟨j,hj⟩ (h.2.symm.trans hs))
  have hg := loop_ok ht (i := i.val) (by omega) i.isLt
  simp only [beq_iff_eq,hh] at hg
  rw [← hg,hf _ i.isLt,← hs,rename_face]

theorem of_verified (ha : loop 0 120 (fun t => validAction (action t)) = true)
    (hf : Represents F v) (ht : verified v = true) :
    ∃ (k : ℕ) (e : Relabel), k < 256 ∧ target k ≠ 0 ∧ Represents (renameFamily e F) (target k) := by
  simp only [verified,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at ht
  have hh := loop_ok ha (i := suggest v / 256) (by omega) ht.1.1
  obtain ⟨e,he⟩ := transport_code hf hh ht.2
  exact ⟨suggest v % 256,e,Nat.mod_lt _ (by decide),ht.1.2,he⟩

theorem code_unique {G : Family} (hf : Represents F v) (hg : Represents G v) :
    F = G := by
  ext X
  obtain ⟨i,rfl⟩ := letter_exists X
  rw [← hf i i.isLt,← hg i i.isLt]

end Wilf.Six.Orbits
