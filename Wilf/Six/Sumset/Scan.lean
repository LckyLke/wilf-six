module

public import Init

/-!
For six residues the coefficients in the cube sum to 216.
Each coefficient fits in a nine-bit digit, including the offset 255.
The formula in countS tests the high bit of each digit after this
offset is added. Evaluating at 512 modulo 511 then counts the flags.
-/

@[expose] public section
namespace Wilf.Six.Sumset

def countS (m p : Nat) :=
  let v := 512^m-1
  let c := v / 511
  (((p^3 % v + 255*c) &&& (256*c)) / 256) % 511

def loop (base n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | n+1 => f (base+n) && loop base n f

def allowed (m d x : Nat) :=
  d == 1 || (Nat.ble d (Nat.gcd x m) && Nat.ble d (Nat.gcd (x-d) m))

def candidate (m d a b c e : Nat) :=
  Nat.ble (countS m (1+512^d+512^a+512^b+512^c+512^e)) (min (m-1) 48)

def checkFirst (m d a : Nat) :=
  !(allowed m d a) ||
    loop (a+1) (m-1-a) fun b =>
      !(allowed m d b) ||
        loop (b+1) (m-1-b) fun c =>
          !(allowed m d c) ||
            loop (c+1) (m-1-c) fun e =>
              !(allowed m d e) || candidate m d a b c e

def checkPair (m d : Nat) := loop (d+1) (m-1-d) (checkFirst m d)

def other (m : Nat) :=
  loop 2 (m-2) fun d => (!(m%d == 0)) || checkPair m d

def tested (m : Nat) := checkPair m 1 && other m

theorem step {m a : Nat} (h : checkFirst m 1 (2+a) = true)
    (ht : loop 2 a (checkFirst m 1) = true) :
    loop 2 (a+1) (checkFirst m 1) = true := by
  simp only [loop,h,ht,Bool.and_self]

theorem combine {m : Nat} (h : loop 2 (m-1-1) (checkFirst m 1) = true)
    (h' : other m = true) : tested m = true := by
  exact Bool.and_eq_true_iff.mpr ⟨h,h'⟩

end Wilf.Six.Sumset
