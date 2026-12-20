module

public import Wilf.Six.Charge.Bound

/-!
The comparison below only involves finite letter sets and bounded
natural numbers. A plan chooses the prices on this finite box. The
global row bound is automatic, even if a plan fails every local test.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open Orbits

def Fits (E : Entry) (F : Family) (light : Letters) (B : Plan) : Prop :=
  ∀ D, InDomain F light E.p E.height E.hi D →
    B.price E F D ≤ (E.interval F light (B.price E F)).cost D

def LocalPrices (p : ℕ) : Prop :=
  ∀ E, Listed E → E.p = p →
  ∀ k ∈ representatives, (E.family = k ∨ E.family = 0) →
  ∀ F, Represents F (target k) → FaceFamily F p →
  ∀ x : Fin 32, E.palette.testBit x = true →
    ∃ (e : Relabel) (B : Plan), Fits E (renameFamily e F) (renameSet e (letters x)) B

theorem LocalPrices.prices {p : ℕ} (h : LocalPrices p) : Prices p := by
  intro E he hp k hk hke F hF hf x hx
  obtain ⟨e,B,ht⟩ := h E he hp k hk hke F hF hf x hx
  refine ⟨e,B.price E (renameFamily e F), B.rows _ _ _ ?_,ht⟩
  refine mem_image.mpr ⟨{e.symm 0},hf.singles _,?_⟩
  simp [renameSet]

theorem six_of_local (h₃ : LocalPrices 3) (h₄ : LocalPrices 4) : StatementCheck.Plain 6 :=
  six_of_prices h₃.prices h₄.prices

end Wilf.Six.Charge
