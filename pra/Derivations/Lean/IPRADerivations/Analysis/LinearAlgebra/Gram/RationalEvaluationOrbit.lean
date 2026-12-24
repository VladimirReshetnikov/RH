import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RootPowerSum

/-! # Reading the first terms of a cyclic orbit

Up to the last basis column, reading the sum with stride s gives
the geometric series in w^s. The next term is kept separate, so the
argument needs no formula for the last column of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (root_power_sum_succ)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matMul_zero_right matMul_zero_left)
open RationalCyclicAction (power subst_power power_mul orbitSum subst_orbitSum orbit_zero orbit_succ)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right matMul_add_left)
open RationalMatrixValuation (nat_scale_add nat_scale_congr)
open RationalNaturalScaling (scale_zero)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U A B m b s : PTm n}

def readFirst (w m A : PTm n) :=
  matMul (evaluationRow w m) (matMul A (stdCol m zero) m m one) one m one

ipra_subst readFirst [subst_matMul,subst_stdCol,subst_evaluationRow]

theorem readFirst_congr (w : PTm n) (eq : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matEq (readFirst w m A) (readFirst w m B) one one :=
  matMul_congr_right _ _ _ _ (matMul_congr_left _ _ _ _ eq)

theorem readFirst_zero (w m : PTm n) :
    Γ ⊢[PRAAx] matEq (readFirst w m (zeroMat m m)) (zeroMat one one) one one :=
  matEq_trans (matMul_congr_right _ _ _ _ (matMul_zero_left _ _ _ _)) (matMul_zero_right _ _ _ _)

theorem read_orbit_succ (w U m s i : PTm n) :
    let V := power U m s
    Γ ⊢[PRAAx] matEq (readFirst w m (orbitSum V m (succ i)))
      (matAdd (readFirst w m (orbitSum V m i)) (readFirst w m (power U m (i*s))) one one)
      one one := by
  intro V
  refine matEq_trans (readFirst_congr w (matEq_of_eq (orbit_succ V m i))) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (matMul_add_left _ _ _ _ _ _)) ?_
  exact matEq_trans (matMul_add_right _ _ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (readFirst_congr w (power_mul U m s i)))

theorem read_orbit_prefix (w : PTm n) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] m ≐ b*s) :
    Γ ⊢[PRAAx] matEq (readFirst w m (orbitSum (power U m s) m b))
      (scaleMat (natCode (gd one (pw w s) b)) (identityMat one) one one) one one := by
  ipra_binduct_upto b using [subst_matEq,subst_readFirst,subst_orbitSum,subst_power,subst_scaleMat,
    subst_natCode,subst_identityMat,gd,pw,subst_ap2,subst_pairT]
  · refine matEq_trans (readFirst_congr w (matEq_of_eq (orbit_zero _ _))) ?_
    exact matEq_trans (readFirst_zero w m) (matEq_symm (matEq_trans
      (nat_scale_congr _ _ _ (gd_zero _ _)) (scale_zero _ _ _)))
  · ipra_step [ih,hi] with [cols,hs,dim] using [subst_matEq,subst_readFirst,subst_orbitSum,
      subst_power,subst_scaleMat,subst_natCode,subst_identityMat,subst_cyclicColumns,gd,pw,
      subst_ap2,subst_pairT]
    have range := lt_congr (.eqRefl _) dim.eqSymm (Order.mul_lt_mul_right hs hi)
    refine matEq_trans (read_orbit_succ _ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq ih (evaluation_cyclic _ cols range)) ?_
    exact matEq_trans (nat_scale_add _ _ _ _ _) (nat_scale_congr _ _ _ (root_power_sum_succ _ _ _).eqSymm)

#print axioms subst_readFirst
#print axioms readFirst_congr
#print axioms readFirst_zero
#print axioms read_orbit_succ
#print axioms read_orbit_prefix

end LeanProofs.IPRA.Analysis.RationalMetricGraph
