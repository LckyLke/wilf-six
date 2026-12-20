module

public import Wilf.Six.Charge.Normalization

/-!
The unrestricted statement follows from one closed Boolean equality.
The hypothesis is visible here so this theorem cannot be mistaken for
a solution of the unconditional comparison target.
-/

@[expose] public section

namespace Wilf

open Classical in
theorem wilf_six_plain_of_scan
    (checked : Six.Charge.records.all Six.Charge.Scan.check = true)
    (A : Finset ℕ) (hA : A.card ≤ 6)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card :=
  Six.Charge.Scan.six_of_scan checked A hA hfin c hc

end Wilf
