module

public import Wilf.Six.Sumset.Cube

/-!
Translate a pair to zero and a positive divisor using a unit.
Minimality is taken over all such divisors and pairs. This also
bounds the two gcds used to discard entries in each of the four
nested loops.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Sumset

variable {m : ℕ} [NeZero m]

def affine (f : Fin 6 → ZMod m) (u : (ZMod m)ˣ) (z : ZMod m) (i : Fin 6) :=
  (u : ZMod m) * (f i - z)

omit [NeZero m] in
theorem affine_inj {f : Fin 6 → ZMod m} (hf : Function.Injective f)
    (u : (ZMod m)ˣ) (z : ZMod m) : Function.Injective (affine f u z) := by
  intro i j h
  exact hf (sub_left_inj.mp (u.isUnit.mul_right_inj.mp h))

omit [NeZero m] in
theorem affine_card (f : Fin 6 → ZMod m) (u : (ZMod m)ˣ) (z : ZMod m) :
    #(tripleSums (affine f u z)) = #(tripleSums f) := by
  let g : ZMod m → ZMod m := fun x => (u : ZMod m) * (x - (z+z+z))
  have hg : Function.Injective g := fun _ _ h => sub_left_inj.mp (u.isUnit.mul_right_inj.mp h)
  have he : total (affine f u z) = g ∘ total f := by
    funext t
    dsimp only [g,affine,total,Function.comp_apply]
    ring
  change #(triples.image (total (affine f u z))) = #(triples.image (total f))
  rw [he,← image_image,card_image_of_injective _ hg]

theorem divisor_le {x : ZMod m} (hx : x ≠ 0) {d : ℕ} (hd : d ∣ m)
    {u : (ZMod m)ˣ} (he : x = (u : ZMod m) * d) :
    0 < d ∧ d < m ∧ d ≤ Nat.gcd x.val m := by
  have hp := NeZero.pos m
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  have hlt : d < m := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hp hd) ?_
    rintro rfl
    simp at he
    contradiction
  have hval : d ∣ x.val := by
    rw [he,ZMod.val_mul,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
    exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_left _ _)
  exact ⟨hpos,hlt,Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp) (Nat.dvd_gcd hval hd)⟩

structure Normalized (f : Fin 6 → ZMod m) (d : ℕ) : Prop where
  inj : Function.Injective f
  positive : 0 < d
  lt : d < m
  divides : d ∣ m
  zero : ∃ i, (f i).val = 0
  next : ∃ i, (f i).val = d
  gcd : ∀ i j, i ≠ j → d ≤ Nat.gcd (f i - f j).val m

theorem normalize (f : Fin 6 → ZMod m) (hf : Function.Injective f) :
    ∃ (g : Fin 6 → ZMod m) (d : ℕ), Normalized g d ∧
      #(tripleSums g) = #(tripleSums f) := by
  classical
  let P (d : ℕ) := d ∣ m ∧ ∃ (i j : Fin 6) (u : (ZMod m)ˣ),
    i ≠ j ∧ f i - f j = (u : ZMod m) * d
  have ex : ∃ d, P d := by
    obtain ⟨d,hd,_,⟨u,rfl⟩,he⟩ := ZMod.eq_unit_mul_divisor (f 0 - f 1)
    exact ⟨d,hd,0,1,u,by decide,he⟩
  let d := Nat.find ex
  obtain ⟨hd,i,j,u,hij,he⟩ := show P d from Nat.find_spec ex
  obtain ⟨hp,hlt,_⟩ := divisor_le (sub_ne_zero.mpr (hf.ne hij)) hd he
  let g := affine f u⁻¹ (f j)
  have hg := affine_inj hf u⁻¹ (f j)
  refine ⟨g,d,⟨hg,hp,hlt,hd,⟨j,by simp [g,affine]⟩,⟨i,?_⟩,?_⟩,affine_card _ _ _⟩
  · simp [g,affine,he,← mul_assoc,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
  · intro a b hab
    obtain ⟨δ,hδ,_,⟨w,rfl⟩,hw⟩ := ZMod.eq_unit_mul_divisor (g a - g b)
    have h₁ : f a - f b = ((u*w : (ZMod m)ˣ) : ZMod m)*δ := by
      rw [Units.val_mul,mul_assoc,← hw]
      simp only [g,affine,← mul_sub,sub_sub_sub_cancel_right,← mul_assoc,
        Units.mul_inv,one_mul]
    have hmin : d ≤ δ := Nat.find_min' ex (show P δ from ⟨hδ,a,b,u*w,hab,h₁⟩)
    exact hmin.trans (divisor_le (sub_ne_zero.mpr (hg.ne hab)) hδ hw).2.2

end Wilf.Six.Sumset
