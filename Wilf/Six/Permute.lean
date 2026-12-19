module

public import Wilf.Six.Domain

/-!
Symmetries of the finite comparison. A permutation acts on all the
letter sets at once. In particular it acts on the set of light
generators even if the generators have different weights.
-/

@[expose] public section
open Finset
namespace Wilf.Six

abbrev Relabel := Equiv.Perm Dir

def renameSet (e : Relabel) (X : Finset Dir) := X.map e.toEmbedding

def renameFamily (e : Relabel) (F : Family) := F.image (renameSet e)

def renameData (e : Relabel) (D : Data5) : Data5 :=
  { D with X := renameSet e D.X, added := renameSet e D.added, old := renameSet e D.old }

variable {X Y : Finset Dir} {F : Family} {lights : Finset Dir} {p J upper : ℕ} {D : Data5}

@[simp] theorem rename_card (e : Relabel) (Z : Finset Dir) :
    (renameSet e Z).card = Z.card := card_map _

@[simp] theorem rename_sub (e : Relabel) :
    renameSet e X ⊆ renameSet e Y ↔ X ⊆ Y := map_subset_map

@[simp] theorem rename_mem (e : Relabel) (i : Dir) (Z : Finset Dir) :
    e i ∈ renameSet e Z ↔ i ∈ Z := by simp [renameSet]

theorem rename_inj (e : Relabel) : Function.Injective (renameSet e) := by
  intro X Y h
  ext i
  rw [← rename_mem e i X,h,rename_mem]

@[simp] theorem rename_face (e : Relabel) :
    renameSet e X ∈ renameFamily e F ↔ X ∈ F :=
  by simp [renameFamily,mem_image,(rename_inj e).eq_iff]

theorem rename_links (e : Relabel) (F : Family) (X : Finset Dir) :
    links (renameFamily e F) (renameSet e X) = renameSet e (links F X) := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have he : insert (e j) (renameSet e X) = renameSet e (insert j X) :=
    (map_insert e.toEmbedding j X).symm
  rw [rename_mem]
  simp only [links,mem_filter,mem_sdiff,mem_univ,he,rename_face,rename_mem]

@[simp] theorem rename_absent (e : Relabel) (D : Data5) :
    (renameData e D).absent = renameSet e D.absent := by
  simp only [Data5.absent,renameData,renameSet,map_union,Finset.map_sdiff,map_univ_equiv]

@[simp] theorem rename_unlit (e : Relabel) (Z : Finset Dir) :
    univ \ renameSet e Z = renameSet e (univ \ Z) := by
  simp only [renameSet,Finset.map_sdiff,map_univ_equiv]

@[simp] theorem rename_big (e : Relabel) (B Z : Finset Dir) (l : ℕ) :
    leastBig (renameSet e B) (renameSet e Z) l = leastBig B Z l := by
  have he : renameSet e Z ∩ renameSet e B = renameSet e (Z ∩ B) := (map_inter Z B).symm
  simp only [leastBig,rename_sub,he,rename_card]

@[simp] theorem rename_mass (e : Relabel) (D : Data5) :
    (renameData e D).lineMass = D.lineMass := by
  rw [Data5.lineMass,rename_absent,rename_card]
  rfl

@[simp] theorem rename_depth (e : Relabel) (D : Data5) (Z : Finset Dir) (p : ℕ) :
    (renameData e D).depth (renameSet e Z) p = D.depth Z p := by
  simp only [Data5.depth,renameData,rename_sub]

theorem InDomain.rename (h : InDomain F lights p J upper D) (e : Relabel) :
    InDomain (renameFamily e F) (renameSet e lights) p J upper (renameData e D) := by
  refine ⟨(rename_face e).mpr h.support,?_,(rename_sub e).mpr h.oldAllowed,h.heightCap,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (renameData e D).X = renameSet e D.X from rfl,rename_links]
    exact (rename_sub e).mpr h.freshAllowed
  · rw [rename_absent,rename_card]
    exact h.terminal
  · simp only [renameData,rename_card,rename_links]
    exact fun hl => congrArg (renameSet e) (h.faceLinks hl)
  · intro hl Y hy hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    simp only [renameData,rename_card] at hl ⊢
    exact h.faceHeight hl Z hz ((rename_sub e).mp hx)
  · simp only [renameData,rename_unlit,rename_big]
    exact h.heavy
  · rw [rename_absent]
    simp only [renameData,rename_unlit,rename_big,rename_sub]
    exact h.blocked
  · simp only [renameData,rename_card]
    exact h.feasibleMass
  · simp only [renameData,rename_card]
    exact h.limit

/-- It suffices to check a local inequality on representatives, provided
    the price is invariant under the chosen automorphisms. -/
theorem local_orbits (f : Data5 → ℤ) (rep : Data5 → Prop)
    (hrep : ∀ D, InDomain F lights p J upper D →
      ∃ e : Relabel, renameFamily e F = F ∧ renameSet e lights = lights ∧
        rep (renameData e D) ∧ f (renameData e D) = f D)
    (htest : ∀ D, InDomain F lights p J upper D → rep D → 0 ≤ f D)
    (D : Data5) (h : InDomain F lights p J upper D) : 0 ≤ f D := by
  obtain ⟨e,hF,hL,hr,he⟩ := hrep D h
  have h' := h.rename e
  rw [hF,hL] at h'
  rw [← he]
  exact htest _ h' hr

end Wilf.Six
