module

public import Wilf.Five.Layers

@[expose] public section

namespace Wilf

abbrev V5 := VN 5
abbrev Stair5 := StairN 5

end Wilf

namespace Wilf.Six

/-! Integer linear combinations. The price of an edge is a base value
    plus one nonnegative bonus for each height threshold above its target. -/

structure Rate where
  base : ℤ
  a : ℕ
  b : ℕ
  c : ℕ

def Rate.get (v : Rate) (h : ℕ) : ℤ :=
  v.base + (if h < 1 then (v.a : ℤ) else 0) +
    (if h < 2 then (v.b : ℤ) else 0) + (if h < 3 then (v.c : ℤ) else 0)

structure Plan where
  kind : ℕ
  x : ℕ → ℕ
  mass : ℤ
  letters : ℤ
  axes : ℤ
  shift : ℕ
  rank : ℕ
  step : ℕ
  L : ℕ → ℤ
  P : ℕ → ℤ
  Z : ℕ → ℕ → ℕ
  E : ℕ → ℕ → Rate
  U : ℕ → ℕ → Rate
  bonus : ℕ → ℕ → ℕ → ℤ
  target : ℤ

structure Word where
  s : ℕ
  h : ℕ
  l : ℕ
  t : ℕ
  r : ℕ
  d : ℕ

def Word.b (p : Word) : ℕ := p.t + p.r + p.d

def marks (s t r : ℕ) : ℕ :=
  if t+r = 0 then 6-s else if t+r = 1 ∧ t = 0 then 1 else 0

def rankMarks (a s t r : ℕ) : ℕ :=
  if t+r < a then 5-s else if t+r = a then r else 0

def rankVal (a s t r : ℕ) : ℤ :=
  (min a (t+r) : ℕ) - (rankMarks a s t r : ℤ)

def stepVal (s h d : ℕ) : ℤ :=
  (if 4 ≤ s ∧ 0 < h then (d : ℤ) else 0) - (if s = 5 then 4 else 0)

def zVal (i j : ℕ) (p : Word) : ℤ :=
  if p.s = i then ((if j ≤ p.h then (i : ℤ) else 0) -
    (if p.h = j then (p.l : ℤ) else 0)) else 0

namespace Plan

def rate (f : ℕ → ℕ → Rate) (s l h : ℕ) : ℤ :=
  if 2 ≤ l ∧ l ≤ 20 then (f s (l-1)).get h else 0

def flow (C : Plan) (p : Word) : ℤ :=
  let s := p.s
  let l := p.l
  let h := p.h
  let a := s - p.t
  let b := 5 - s - p.r
  (s : ℤ)*rate C.E s l h + (l : ℤ)*rate C.U s l h -
    ((a : ℤ)*rate C.E s (l+1) (h-1) +
     ((l-p.d+a : ℕ) : ℤ)*rate C.U s (l+1) (h-1) +
     (b : ℤ)*(rate C.E (s+1) (l+1) (h-1) + rate C.U (s+1) (l+1) (h-1)))

def layer (C : Plan) (j : ℕ) (p : Word) : ℤ :=
  (C.Z p.s j : ℤ) * zVal p.s j p

def lines (C : Plan) (p : Word) : ℤ :=
  (↑(5-p.s-p.r : ℕ) : ℤ)*C.L p.s - (p.t : ℤ)*C.L (p.s-1) +
      ((p.s : ℤ) - p.d)*C.P p.s

def graph (C : Plan) (p : Word) : ℤ :=
  if p.l = p.s then C.bonus p.s p.h p.r else 0

def cost (C : Plan) (p : Word) : ℤ :=
  C.mass + (if p.l = 1 then C.letters else 0) +
  (if p.s = 1 then (p.t : ℤ)*C.axes else 0) +
  (1 - (marks p.s p.t p.r : ℤ)) * C.shift +
  rankVal 2 p.s p.t p.r * C.rank +
  stepVal p.s p.h p.d * C.step +
  C.lines p + C.layer 1 p + C.layer 2 p + C.layer 3 p + C.graph p + C.flow p

def rhs (C : Plan) (m : ℕ) : ℤ :=
  (m-1 : ℤ)*C.mass + 5*C.letters + 5*C.axes + 5*(C.shift : ℤ) + 5*(C.rank : ℤ) + C.target

def sum26 (f : ℕ → ℕ) : ℕ := f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26

def sq (C : Plan) : ℕ := sum26 fun i => C.x i ^ 2

def credit (C : Plan) (b : ℕ) : ℕ :=
  sum26 fun i => if i ≤ b then C.x i else 0

def limit (C : Plan) (p : Word) : ℤ :=
  ((20000000000*p.h*p.b + 200000*C.credit p.b : ℕ) : ℤ) - 40000000000 - C.sq

def Good (C : Plan) (p : Word) : Prop := C.cost p ≤ C.limit p

def Margin (C : Plan) (m : ℕ) : Prop :=
  (C.sq : ℤ) + 30000000000 < C.rhs m

instance (C : Plan) (p : Word) : Decidable (C.Good p) := by unfold Good; infer_instance
instance (C : Plan) (m : ℕ) : Decidable (C.Margin m) := by unfold Margin; infer_instance

end Plan

/-- Unrestricted comparison, with a separate option for bounded support. -/
def allowed (k s _h _l r : ℕ) : Bool :=
  k == 0 || (s ≤ k && (s != k || r == 5-s))

def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n+1, f => f (n+1) && allTo n f

def inc (C : Plan) (s h t r d δ : ℕ) : Bool :=
  decide (C.cost ⟨s,h,22,t,r,d+δ⟩ ≤ C.cost ⟨s,h,21,t,r,d⟩ + ↑(20000000000*h*δ : ℕ))

def cell (C : Plan) (s l h t r : ℕ) : Bool :=
  if (t+r == 5) != (h == 0) || !allowed C.kind s h l r then true
  else allTo (if t == 0 || t == s then 0 else l-s) fun u =>
    let d := if t == s then l else t+u
    decide (C.Good ⟨s,h,l,t,r,d⟩) &&
      (l != 21 || ((t == s || inc C s h t r d 0) && (t == 0 || inc C s h t r d 1)))

def segment (C : Plan) (s l : ℕ) : Bool :=
  allTo 4 fun h => allTo s fun t => allTo (5-s) fun r => cell C s l h t r

def checked (C : Plan) : Bool :=
  allTo 4 fun i => allTo (20-i) fun q => segment C (i+1) (i+1+q)

end Wilf.Six
