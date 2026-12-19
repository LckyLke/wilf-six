module

public import Wilf.Six.Orbits.Check
public import Wilf.Six.Orbits.Transport
public import Wilf.Six.Entries

/-! The 145 support representatives suffice for the interval construction.
A second permutation of the letters may be chosen after the set of light
letters is known. -/

@[expose] public section
open Finset
namespace Wilf.Six
open Orbits

variable {F : Family} {p a b : ℕ}

theorem orbit_coverage (hf : FaceFamily F p) (hlo : 3 ≤ p) (hhi : p ≤ 4) :
    ∃ k ∈ representatives, ∃ e : Relabel, Represents (renameFamily e F) (target k) := by
  obtain ⟨v,hv,ht⟩ := walk_sound hf hlo hhi (by decide : 0+32=32)
    (fun _ hx => (Nat.not_lt_zero _ hx).elim) (by decide) walk_check
  obtain ⟨k,e,hk,hn,he⟩ := of_verified action_check hv ht
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,hn⟩,e,he⟩

theorem renameSet_trans (e t : Relabel) (X : Finset Dir) :
    renameSet t (renameSet e X) = renameSet (e.trans t) X := by
  simp only [renameSet, Finset.map_map]
  rfl

theorem renameFamily_trans (e t : Relabel) (F : Family) :
    renameFamily t (renameFamily e F) = renameFamily (e.trans t) F := by
  simp only [renameFamily,image_image,Function.comp_def,renameSet_trans]

theorem renameFamily_valid (e : Relabel) (h : FaceFamily F p) :
    FaceFamily (renameFamily e F) p := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact mem_image.mpr ⟨{j},h.singles j,by simp [renameSet]⟩
  · intro X hX
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    rw [← card_pos,rename_card]
    exact card_pos.mpr (h.nonempty _ hY)
  · intro X hX Y hY hn
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hX
    have hh : renameSet e (renameSet e.symm Y) = Y := by
      ext i
      simp [renameSet,mem_map_equiv]
    have hs : renameSet e.symm Y ⊆ Z := (rename_sub e).mp (by rwa [hh])
    have hn' : (renameSet e.symm Y).Nonempty := by
      rw [← card_pos,rename_card]
      exact card_pos.mpr hn
    exact mem_image.mpr ⟨_,h.closed Z hZ _ hs hn',hh⟩
  · intro X hX
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    rw [rename_card]
    exact h.bound _ hY
  · obtain ⟨X,hX,hc⟩ := h.top
    exact ⟨renameSet e X,(rename_face e).mpr hX,(rename_card e X).trans hc⟩

/-- Only recorded support representatives enter this obligation. Each
representative still needs the light-letter choices and the inequalities
for every interval covering the requested multiplicities. -/
def OnRepresentatives (p a b : ℕ) : Prop :=
  ∀ k ∈ representatives, ∀ F, Represents F (target k) → FaceFamily F p →
  ∀ lights m, a ≤ m → m ≤ b → Selected p m lights →
    ∃ (E : Entry) (e : Relabel) (price : Data5 → ℤ),
      Listed E ∧ E.p = p ∧ E.lo ≤ m ∧ m ≤ E.hi ∧
      (E.interval (renameFamily e F) (renameSet e lights) price).Rows ∧
      ∀ D, InDomain (renameFamily e F) (renameSet e lights) E.p E.height E.hi D →
        price D ≤ (E.interval (renameFamily e F) (renameSet e lights) price).cost D

theorem OnRepresentatives.assembly (h : OnRepresentatives p a b)
    (hlo : 3 ≤ p) (hhi : p ≤ 4) : AssemblyFor Listed p a b := by
  intro F hF lights m ha hb hs
  obtain ⟨k,hk,e,he⟩ := orbit_coverage hF hlo hhi
  have hs' : Selected p m (renameSet e lights) := by
    simpa only [Selected,← card_pos,rename_card] using hs
  obtain ⟨E,t,price,h1,h2,h3,h4,hr,ht⟩ :=
    h k hk _ he (renameFamily_valid e hF) _ m ha hb hs'
  rw [renameFamily_trans,renameSet_trans] at hr ht
  exact ⟨E,e.trans t,price,h1,h2,h3,h4,hr,ht⟩

theorem six_of_representatives (h₃ : OnRepresentatives 3 22 163)
    (h₄ : OnRepresentatives 4 57 304) : StatementCheck.Plain 6 :=
  six_of_assembly (h₃.assembly (by decide) (by decide))
    (h₄.assembly (by decide) (by decide))

end Wilf.Six
