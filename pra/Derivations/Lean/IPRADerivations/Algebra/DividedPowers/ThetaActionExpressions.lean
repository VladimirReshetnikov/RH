import IPRADerivations.Algebra.DividedPowers.ThetaCoordinateExpressions

/-! # Fixed expressions for the two numerators of a theta action

The correction e cancels from B A' − B' A. Factoring out the common
D² and H terms avoids computing e or A again for the velocity. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.ThetaCoordinates

open SeriesExpr RationalMap

variable {T U R : Type} [CommRing R]

def coordinateExpr (a k e w x D D₁ D₂ : T) : SeriesExpr T :=
  atom w * atom w * numExpr a k e x D D₁ D₂

def velocityExpr (a k w x D D₁ D₂ D₃ : T) : SeriesExpr T :=
  let two := (1 : SeriesExpr T) + 1
  let four := two + two
  let six := four + two
  let aa := atom a * atom a
  let xx := atom x * atom x
  let h := four * atom x + four * (xx * atom x) + aa * xx
  let l := two + six * xx + aa * atom x
  let lx := (six + six) * atom x + aa
  let B := atom D * atom D
  let u := atom D₁ * atom D
  let Q := atom D₂ * atom D - atom D₁ * atom D₁
  let Qx := atom D₃ * atom D - atom D₂ * atom D₁
  atom w * atom w * atom w *
    (B * (atom k * B - ((two + 1) * l * Q + lx * u)) - h * (B * Qx - two * u * Q))

theorem map_coordinateExpr (f : T → U) (a k e w x D D₁ D₂ : T) :
    (coordinateExpr a k e w x D D₁ D₂).map f =
      coordinateExpr (f a) (f k) (f e) (f w) (f x) (f D) (f D₁) (f D₂) := rfl

theorem map_velocityExpr (f : T → U) (a k w x D D₁ D₂ D₃ : T) :
    (velocityExpr a k w x D D₁ D₂ D₃).map f =
      velocityExpr (f a) (f k) (f w) (f x) (f D) (f D₁) (f D₂) (f D₃) := rfl

theorem value_coordinateExpr (f : T → R) (a k e w x D D₁ D₂ : T) :
    value f (coordinateExpr a k e w x D D₁ D₂) =
      f w ^ 2 * numerator (f a) (f k) (f e) (f x) (f D) (f D₁) (f D₂) := by
  rw [pow_two, ← value_numExpr]
  rfl

theorem value_velocityExpr (f : T → R) (e : R) (a k w x D D₁ D₂ D₃ : T) :
    value f (velocityExpr a k w x D D₁ D₂ D₃) =
      f w ^ 3 * (f D ^ 2 * numeratorX (f a) (f k) e (f x) (f D) (f D₁) (f D₂) (f D₃) -
        2 * f D₁ * f D * numerator (f a) (f k) e (f x) (f D) (f D₁) (f D₂)) := by
  let two : R := 1 + 1
  let four := two + two
  let six := four + two
  let aa := f a * f a
  let xx := f x * f x
  let h := four * f x + four * (xx * f x) + aa * xx
  let l := two + six * xx + aa * f x
  let lx := (six + six) * f x + aa
  let B := f D * f D
  let u := f D₁ * f D
  let Q := f D₂ * f D + -(f D₁ * f D₁)
  let Qx := f D₃ * f D + -(f D₂ * f D₁)
  change f w * f w * f w *
    (B * (f k * B + -((two + 1) * l * Q + lx * u)) + -(h * (B * Qx + -(two * u * Q)))) = _
  dsimp only [h,l,lx,B,u,Q,Qx,xx,aa,six,four,two,numerator,numeratorX,H,K]
  ring

#print axioms map_coordinateExpr
#print axioms map_velocityExpr
#print axioms value_coordinateExpr
#print axioms value_velocityExpr

end LeanProofs.IPRA.Algebra.DividedPowers.ThetaCoordinates
