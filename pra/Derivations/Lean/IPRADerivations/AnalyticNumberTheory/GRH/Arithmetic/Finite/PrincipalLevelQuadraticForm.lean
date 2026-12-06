import IPRADerivations.Core.LinearCombination

/-! Binary quadratic form identities for the original principal level.
The middle coefficient is `2m+1` and the norm basis satisfies
`ω² − ω + D = 0`, where `4D−1` is the positive field parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelQuadraticForm

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Form (n : ℕ) where
  leading : ZT n
  middleHalf : ZT n
  trailing : ZT n

def middle (f : Form n) : ZT n := f.middleHalf+f.middleHalf+ZT.natLit 1

def value (f : Form n) (x y : ZT n) : ZT n :=
  f.leading*ZT.sq x+middle f*x*y+f.trailing*ZT.sq y

def discriminant (D : ZT n) (f : Form n) : Fm PTm n :=
  ZT.eq (D+f.middleHalf*(f.middleHalf+ZT.natLit 1)) (f.leading*f.trailing)

def norm (D u v : ZT n) : ZT n := ZT.sq u+u*v+D*ZT.sq v

def productFirst (f : Form n) (x y X Y : ZT n) : ZT n :=
  f.leading*x*X+f.trailing*y*Y+(f.middleHalf+ZT.natLit 1)*x*Y+f.middleHalf*X*y

def productSecond (x y X Y : ZT n) : ZT n := X*y-x*Y

/-- Two values of one quadratic form have a product represented by
the norm of explicit integral coordinates. -/
theorem norm_of_common_form (D : ZT n) (f : Form n) (x y X Y : ZT n)
    (disc : Γ ⊢[PRAAx] discriminant D f) :
    Γ ⊢[PRAAx] ZT.eq (norm D (productFirst f x y X Y) (productSecond x y X Y))
      (value f x y*value f X Y) := by
  unfold discriminant at disc
  ipra_lc [norm, productFirst, productSecond, value, middle]
    ZT.toZ Γ (ZT.sq (productSecond x y X Y))*ZT.toZ_eq disc

/-- For the original two primes, the computed coordinates give their
product as a norm in the integral basis. -/
theorem principal_norm (D : ZT n) (f : Form n) (x y X Y : ZT n) (p q : PTm n)
    (disc : Γ ⊢[PRAAx] discriminant D f)
    (left : Γ ⊢[PRAAx] ZT.eq (value f x y) (ZT.ofNat p))
    (right : Γ ⊢[PRAAx] ZT.eq (value f X Y) (ZT.ofNat q)) :
    Γ ⊢[PRAAx] ZT.eq (norm D (productFirst f x y X Y) (productSecond x y X Y)) (ZT.ofNat (p*q)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (norm_of_common_form D f x y X Y disc), ZT.toZ_mul, ZT.toZ_eq left, ZT.toZ_eq right]
  ipra_close

/-- Substitute `x+k*y` for the first coordinate. -/
def shear (f : Form n) (k : ZT n) : Form n :=
  ⟨f.leading, f.middleHalf+f.leading*k, value f k (ZT.natLit 1)⟩

/-- Substitute `(-y,x)` for `(x,y)`. -/
def swap (f : Form n) : Form n :=
  ⟨f.trailing, -f.middleHalf-ZT.natLit 1, f.leading⟩

theorem shear_value (f : Form n) (k x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (value (shear f k) (x-k*y) y) (value f x y) := by
  ipra_lc [value, middle, shear]

theorem shear_discriminant (D : ZT n) (f : Form n) (k : ZT n)
    (disc : Γ ⊢[PRAAx] discriminant D f) : Γ ⊢[PRAAx] discriminant D (shear f k) := by
  unfold discriminant at disc ⊢
  ipra_lc [shear, value, middle] ZT.toZ_eq disc

theorem swap_value (f : Form n) (x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (value (swap f) y (-x)) (value f x y) := by
  ipra_lc [value, middle, swap]

theorem swap_discriminant (D : ZT n) (f : Form n)
    (disc : Γ ⊢[PRAAx] discriminant D f) : Γ ⊢[PRAAx] discriminant D (swap f) := by
  unfold discriminant at disc ⊢
  ipra_lc [swap] ZT.toZ_eq disc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelQuadraticForm
