import Mathlib.Algebra.Ring.Defs

/-! # Fixed polynomial expressions for series calculations

Use one expression for the computations in ordinary and divided
powers. The tangent is the formal derivative along prescribed
derivatives of its inputs. The size of the expression is fixed
externally, while the precision of its tables can be an iPRA term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

inductive SeriesExpr (T : Type) where
  | atom (x : T)
  | unit
  | sum (a b : SeriesExpr T)
  | neg (a : SeriesExpr T)
  | prod (a b : SeriesExpr T)

namespace SeriesExpr

variable {T U A : Type}

instance : One (SeriesExpr T) := ⟨unit⟩
instance : Add (SeriesExpr T) := ⟨sum⟩
instance : Neg (SeriesExpr T) := ⟨neg⟩
instance : Sub (SeriesExpr T) := ⟨fun x y => sum x (neg y)⟩
instance : Mul (SeriesExpr T) := ⟨prod⟩

def map (f : T → U) : SeriesExpr T → SeriesExpr U
  | atom x => atom (f x)
  | unit => unit
  | sum x y => sum (map f x) (map f y)
  | neg x => neg (map f x)
  | prod x y => prod (map f x) (map f y)

variable [CommRing A]

def value (v : T → A) : SeriesExpr T → A
  | atom x => v x
  | unit => 1
  | sum x y => value v x + value v y
  | neg x => -value v x
  | prod x y => value v x * value v y

def tangent (v d : T → A) : SeriesExpr T → A
  | atom x => d x
  | unit => 0
  | sum x y => tangent v d x + tangent v d y
  | neg x => -tangent v d x
  | prod x y => tangent v d x * value v y + value v x * tangent v d y

end SeriesExpr

end LeanProofs.IPRA.Algebra
