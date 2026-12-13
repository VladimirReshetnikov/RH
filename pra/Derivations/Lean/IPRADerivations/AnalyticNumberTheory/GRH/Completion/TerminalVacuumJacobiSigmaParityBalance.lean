import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBridge

/-! Move the subtracted product to the opposite side of the Plücker identity, preserving equality at independent sample clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBalance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianNameRingLaws (negativeF negativeData three)
open TerminalVacuumJacobiSigmaParityMinor (minor minorF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prodF (f : PR 2) := multiplyF f f
def prod (f : PR 2) (x y : PTm n) := multiplyData f f x y
def leftF (f : PR 2) := addF (prodF f) (prodF f)
def lhs (f : PR 2) (a b c d : PTm n) := addData (prod f a b) (prod f c d)

def balance (f : PR 2) (a b c d e h : PTm n) :=
  crossEquivalent (leftF f) (prodF f) (lhs f a b c d) (prod f e h)

def relation (f : PR 2) (a b c d e h : PTm n) :=
  crossEquivalent (prodF f) (minorF f f) (prod f a b) (minor f f e d c h)

theorem left_name (f : PR 2) (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d) :
    Γ ⊢[PRAAx] pointCN (leftF f) (lhs f a b c d) :=
  add_fast _ _ _ _ (multiply_fast _ _ _ _ ha hb) (multiply_fast _ _ _ _ hc hd)

private theorem plus (f : PR 2) (x y z : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y) (hz : Γ ⊢[PRAAx] pointCN f z)
    (eq : Γ ⊢[PRAAx] crossEquivalent f (addF f (negativeF f)) x (addData z (negativeData y))) :
    Γ ⊢[PRAAx] crossEquivalent (addF f f) f (addData x y) z := by
  ipra_name_ring with [hx,hy,hz,eq]

private theorem minus (f : PR 2) (x y z : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y) (hz : Γ ⊢[PRAAx] pointCN f z)
    (eq : Γ ⊢[PRAAx] crossEquivalent (addF f f) f (addData x y) z) :
    Γ ⊢[PRAAx] crossEquivalent f (addF f (negativeF f)) x (addData z (negativeData y)) := by
  have rev := cross_symm _ _ _ _ eq
  ipra_name_ring with [hx,hy,hz,rev]

theorem forward (f : PR 2) (a b c d e h : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (eq : Γ ⊢[PRAAx] relation f a b c d e h) :
    Γ ⊢[PRAAx] balance f a b c d e h :=
  plus _ _ _ _ (multiply_fast _ _ _ _ ha hb) (multiply_fast _ _ _ _ hc hd) (multiply_fast _ _ _ _ he hh) eq

theorem reverse (f : PR 2) (a b c d e h : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (eq : Γ ⊢[PRAAx] balance f a b c d e h) :
    Γ ⊢[PRAAx] relation f a b c d e h :=
  minus _ _ _ _ (multiply_fast _ _ _ _ ha hb) (multiply_fast _ _ _ _ hc hd) (multiply_fast _ _ _ _ he hh) eq

#print axioms left_name
#print axioms forward
#print axioms reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBalance
