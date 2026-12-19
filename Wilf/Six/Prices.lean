module

public import Wilf.Six.Orbits.All

/-!
The remaining price obligations after support, interval and light-letter
coverage. The same price must prove both the global row inequality and
every pointwise comparison on the domain. The permutation allows a
certificate for one light set to be reused on its images.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open Orbits

def Prices (p : ℕ) : Prop :=
  ∀ E, Listed E → E.p = p →
  ∀ k ∈ representatives, (E.family = k ∨ E.family = 0) →
  ∀ F, Represents F (target k) → FaceFamily F p →
  ∀ x : Fin 32, E.palette.testBit x = true →
    ∃ (e : Relabel) (price : Data5 → ℤ),
      (E.interval (renameFamily e F) (renameSet e (letters x)) price).Rows ∧
      ∀ D, InDomain (renameFamily e F) (renameSet e (letters x)) E.p E.height E.hi D →
        price D ≤ (E.interval (renameFamily e F) (renameSet e (letters x)) price).cost D

theorem Prices.representatives_ok {p : ℕ} (h : Prices p) (hp : 3 ≤ p) (hp' : p ≤ 4) :
    OnRepresentatives p (Orbits.span p) (Orbits.stop p) := by
  intro k hk F hF hf X m hl hu hs
  obtain ⟨E,x,he,hpE,hkE,ha,hb,hx,rfl⟩ :=
    Orbits.select (coverage hk) hk hf hF hp hp' hl hu hs
  obtain ⟨e,price,hr,ht⟩ := h E he hpE k hk hkE F hF hf x hx
  exact ⟨E,e,price,he,hpE,ha,hb,hr,ht⟩

/-- Sufficient price obligations for the full six-generator statement.
    The support and interval coverage checks have already been discharged. -/
theorem six_of_prices (h₃ : Prices 3) (h₄ : Prices 4) : StatementCheck.Plain 6 :=
  six_of_representatives (h₃.representatives_ok (by decide) (by decide))
    (h₄.representatives_ok (by decide) (by decide))

end Wilf.Six
