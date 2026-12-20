module

public import Wilf.Six.Charge.Local

/-! A light set is chosen only once for a split certificate. A packed
list of permutations carries its other requested sets to that choice.
For an unsplit certificate the comparisons must work for all light sets. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open Orbits Sumset

structure Choice where
  /-- 32 means that the proof ignores the split. -/
  mask : ℕ
  actions : ℕ

namespace Choice

def atMask (c : Choice) (x : ℕ) := (c.actions >>> (7*x)) &&& 127

def ok (c : Choice) (E : Entry) : Bool :=
  c.mask == 32 ||
    (!(E.family == 0) && loop 0 32 fun x =>
      !E.palette.testBit x ||
        let n := c.atMask x
        (Nat.blt n 120 && destination (action n) x == c.mask &&
          matchesAll (target E.family) (action n) (target E.family)))

def permits (c : Choice) (Y : Letters) := c.mask = 32 ∨ Y = letters c.mask

theorem transport {E : Entry} {c : Choice} {F : Family} {k : ℕ}
    (ho : c.ok E = true) (hk : E.family = k ∨ E.family = 0)
    (hf : Represents F (target k)) (x : Fin 32) (hx : E.palette.testBit x = true) :
    ∃ e : Relabel, renameFamily e F = F ∧ c.permits (renameSet e (letters x)) := by
  simp only [ok,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne] at ho
  rcases ho with h|⟨hn,ho⟩
  · have hid : renameSet (Equiv.refl Dir) = id := by funext X; ext i; simp [renameSet]
    exact ⟨Equiv.refl _, by simp [renameFamily,hid], Or.inl h⟩
  have he := hk.resolve_right hn
  subst k
  have ha := loop_ok ho (i := x.val) (by omega) x.isLt
  simp only [hx,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at ha
  have hr := loop_ok action_check (i := c.atMask x) (by omega) ha.1.1
  obtain ⟨e,he⟩ := valid_perm hr
  refine ⟨e,?_,Or.inr ((he _ x.isLt).2.trans (congrArg letters ha.1.2))⟩
  have incl : ∀ X, X ∈ F ↔ renameSet e X ∈ F := by
    intro X
    obtain ⟨i,rfl⟩ := letter_exists X
    obtain ⟨hu,hy⟩ := he _ i.isLt
    have hh := beq_iff_eq.mp (loop_ok ha.2 (i := i.val) (by omega) i.isLt)
    rw [hy,← hf i i.isLt,← hf _ hu,hh]
  ext X
  constructor
  · intro hm
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hm
    exact (incl Y).mp hy
  intro hm
  have hy : renameSet e (renameSet e.symm X) = X := by ext; simp [renameSet,mem_map_equiv]
  exact mem_image.mpr ⟨_,(incl _).mpr (hy.symm ▸ hm),hy⟩

end Choice

def Comparison (E : Entry) (c : Choice) : Prop :=
  ∀ F, FaceFamily F E.p → (E.family ≠ 0 → Represents F (target E.family)) →
  ∃ B : Plan, ∀ light, c.permits light → Fits E F light B

def Ready (E : Entry) (c : Choice) : Prop := c.ok E = true ∧ Comparison E c

theorem local_of_ready (p : ℕ) (h : ∀ E, Listed E → E.p = p → ∃ c, Ready E c) :
    LocalPrices p := by
  intro E he hp k _ hk F hF hf x hx
  obtain ⟨c,ho,hr⟩ := h E he hp
  obtain ⟨e,he,hc⟩ := Choice.transport ho hk hF x hx
  subst p
  obtain ⟨B,hB⟩ := hr F hf (fun hn => by rwa [hk.resolve_right hn])
  exact ⟨e,B,by rw [he]; exact hB _ hc⟩

end Wilf.Six.Charge
