import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisBox

/-! # A square change of coordinates on one axis

The programs for a matrix and its inverse are fixed. Their numerical
parameters vary in the derivation. Transport keeps the original flat
dimension, so consecutive actions can use different shapes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedAxisOperator

open_ipra

open GaussianEnergyShell (threshold vector subst_vector four_le)
open GaussianNamedMatrixFamily (valid subst_valid)
open GaussianNamedInverseBox (le_next next_positive)
open GaussianNamedAxisAction (data address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Op where
  forward : PR 2
  inverse : PR 2
  column : PTm 2
  row : PTm 2

def ready (o : Op) (m N y z : PTm n) :=
  valid o.forward o.inverse o.column o.row m N N y z

def scale (o : Op) (m N z B : PTm n) :=
  GaussianNamedAxisBox.factor o.inverse o.row m N N z B

def act (o : Op) (f : PR 2) (t : PTm 2) :=
  GaussianNamedAxisAction.nameF f o.forward t o.column

ipra_subst ready [subst_valid]
ipra_subst scale [GaussianNamedAxisBox.subst_factor]

theorem le_scale (o : Op) (m N z B : PTm n) : Γ ⊢[PRAAx] le B (scale o m N z B) :=
  le_next _ _

theorem positive (o : Op) (m N z B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (scale o m N z B) :=
  next_positive _ _ hb

theorem threshold_mono {B C : PTm n} (s : PTm n) (h : Γ ⊢[PRAAx] le B C) :
    Γ ⊢[PRAAx] le (threshold s B) (threshold s C) := by
  have hs := mul_le_mul_left two h
  exact mul_le_mul_right _ (mul_le_mul_right _ (Common.mul_le_mul hs hs))

theorem earlier (o : Op) (m N z B s : PTm n) :
    Γ ⊢[PRAAx] le (threshold s (two*B)) (threshold s (two*scale o m N z B)) :=
  threshold_mono _ (mul_le_mul_left two (le_scale o m N z B))

theorem transport (o : Op) (f : PR 2) (t : PTm 2) (A N b m D x y z r B s base : PTm n)
    (shape : Γ ⊢[PRAAx] D ≐ A*N*b) (hm : Γ ⊢[PRAAx] le one m)
    (ok : Γ ⊢[PRAAx] ready o m N y z) (hb : Γ ⊢[PRAAx] le one B)
    (cut : Γ ⊢[PRAAx] le (threshold s (two*scale o m N z B)) (fstT base))
    (src : Γ ⊢[PRAAx] vector f t D x r base (two*B)) :
    Γ ⊢[PRAAx] vector (act o f t) address D (data N N b m x y) r base (two*scale o m N z B) := by
  have hs := positive o m N z B hb
  have bound := le_trans (mul_le_mul_left two (mul_le_mul_left two
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (scale o m N z B) Common.one_le_two))))
    (le_trans (four_le s _ (Common.one_le_two_mul _ hs)) cut)
  ipra_rw [shape] using [subst_vector]
  refine GaussianNamedAxisBox.transport f o.forward o.inverse t o.column o.row
    A N N b m x y z r B base hm ok hb bound ?_
  ipra_rw [shape.eqSymm] using [subst_vector]
  exact src

#print axioms le_scale
#print axioms positive
#print axioms threshold_mono
#print axioms earlier
#print axioms transport

end LeanProofs.IPRA.Analysis.GaussianNamedAxisOperator
