import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricPowerTail
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! Dyadic decay of geometric powers, including rational bases with a certified gap. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GeometricPowerDecay

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product_one_left power)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianReconstructionRoots (distance_zero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each complete block halves the ratio. Remaining factors can only improve the bound. -/
theorem dyadic_of_half (a b k r N : PTm n) (hab : Γ ⊢[PRAAx] le a b)
    (half : Γ ⊢[PRAAx] le (two*pw a k) (pw b k)) (hN : Γ ⊢[PRAAx] le (k*r) N) :
    Γ ⊢[PRAAx] le (unit r*pw a N) (pw b N) := by
  have exactBlocks : Γ ⊢[PRAAx] le (unit r*pw a (k*r)) (pw b (k*r)) :=
    le_congr ((pw_mul_bases two (pw a k) r).eqTrans (congrMul (.eqRefl _) (pw_pow a k r)))
      (pw_pow b k r) (pw_le_pw r half)
  let j := monus N (k*r)
  have read (x : PTm n) : Γ ⊢[PRAAx] pw x N ≐ pw x (k*r)*pw x j :=
    (congrAp2 powF (eq_add_of_le hN) (.eqRefl _)).eqTrans (pw_add x (k*r) j)
  exact le_congr ((mul_assoc (unit r) _ _).eqTrans (congrMul (.eqRefl _) (read a).eqSymm))
    (read b).eqSymm (Common.mul_le_mul exactBlocks (pw_le_pw j hab))

/-- For a positive numerator, a block of length S already suffices. -/
theorem dyadic_homogeneous (S r H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (S*r) H) :
    Γ ⊢[PRAAx] le (unit r*pw S H) (pw (succ S) H) := by
  have half : Γ ⊢[PRAAx] le (two*pw S S) (pw (succ S) S) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hS)
    exact le_congr (by ipra_ring) (congrMul (.eqRefl S) (congrAp2 powF (.eqRefl S) (succ_eq_add_one S).eqSymm))
      (GaussianRationalGeometricPowerTail.finite S one S)
  exact dyadic_of_half S (succ S) S r H (le_succ_self S) half hH

/-- Blocks of length at least p+1 work even when p is zero. -/
theorem block_power (p v t : PTm n) (hv : Γ ⊢[PRAAx] le (succ p) v) :
    Γ ⊢[PRAAx] le (pw two t*pw p (v*t)) (pw (succ p) (v*t)) :=
  dyadic_of_half p (succ p) (succ p) t (v*t) (le_succ_self p) (pw_bernoulli_half p) (mul_le_mul_right t hv)

private theorem ratio_le_coarse (U V B : PTm n) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) : Γ ⊢[PRAAx] le (U*succ B) (B*V) := by
  have split : Γ ⊢[PRAAx] succ B*V ≐ succ B*U+succ B*monus V U :=
    (congrMul (.eqRefl _) (eq_add_of_le huv)).eqTrans (mul_add _ _ _)
  have bound := le_congr (.eqRefl _) (split.eqSymm.eqTrans (succ_mul B V)) (add_le_add_left (succ B*U) gap)
  exact le_of_add_le_add_right (le_congr (congrAdd (mul_comm (succ B) U) (.eqRefl V)) (.eqRefl _) bound)

/-- The exponent depends on the coarse gap floor, so the exact
rational denominator may grow with an independent observation clock. -/
theorem terminal_power_of_gap (U V B N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) (hN : Γ ⊢[PRAAx] le (B*r) N) :
    Γ ⊢[PRAAx] bounded (power (radiusPoint U V) N) one (unit r) := by
  have base := bounded_radius_mono (radiusPoint U V) U V B (succ B) hV (Common.one_le_succ B)
    (ratio_le_coarse U V B huv gap) (radius_bounded U V hV)
  have hP := pw_one_le (Γ := Γ) (Common.one_le_succ B) N
  have pay := le_congr (mul_comm (unit r) (pw B N)) (one_mul (pw (succ B) N)).eqSymm
    (dyadic_homogeneous B r N hB hN)
  exact bounded_radius_mono _ _ _ _ _ hP (unit_positive r) pay
    (bounded_power (radiusPoint U V) B (succ B) N (Common.one_le_succ B) base)

theorem drop_terminal (C U V B j N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) (hN : Γ ⊢[PRAAx] le (B*r) N) :
    let a := radiusPoint C one
    let s := radiusPoint U V
    let e := qmul a (power s j)
    Γ ⊢[PRAAx] distanceBounded (qsub e (qmul a (power s N))) e C (unit r) := by
  intro a s e
  let t := qmul a (power s N)
  let H := unit r
  have hH : Γ ⊢[PRAAx] le one H := unit_positive r
  have small : Γ ⊢[PRAAx] bounded t C H :=
    bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
      (bounded_product_one_left hH (radius_bounded C one (le_refl one)) (terminal_power_of_gap U V B N r hV hB huv gap hN))
  have near := (distance_zero_iff t C H hH).iffMpr small
  exact distance_congr (.eqRefl _) (qsub_zero_right e (qmul_canonical _ _)) (zero_add C) (.eqRefl _)
    (distance_difference_same e t e qzero zero C H hH (distance_refl_zero e H hH) near)

end LeanProofs.IPRA.Analysis.GeometricPowerDecay
