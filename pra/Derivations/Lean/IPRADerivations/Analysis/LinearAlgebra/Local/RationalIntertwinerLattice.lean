import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Foundations.BoundedInduction

/-! # Lattice of multipliers annihilating a rectangular matrix modulo m

Each step imposes one column test in the original order. The running
basis records the intersection of the preceding congruence kernels. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (restriction subst_restriction restriction_full weight_id)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalStarAlgebraTraceForm (regRep subst_regRep colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D W m h j : PTm n}

private def startRect : PTm 4 := identityMat (var 2)

private def stepRect : PTm 6 :=
  restriction (var 1) (regRep (var 2) (var 4) (colOfMat (var 3) (var 0) (var 4)))
    (var 4) (var 5)

def intertwiner (E W d m j : PTm n) :=
  ConciseIPRA.PTm.app (recDef startRect stepRect) ![j,E,W,d,m]

ipra_subst intertwiner

theorem intertwiner_zero (E W d m : PTm n) :
    Γ ⊢[PRAAx] intertwiner E W d m zero ≐ identityMat d := by
  simpa [intertwiner,startRect,subst_identityMat] using
    rec_zero_vecCons (Γ := Γ) startRect stepRect ![E,W,d,m]

theorem intertwiner_succ (E W d m j : PTm n) :
    Γ ⊢[PRAAx] intertwiner E W d m (succ j) ≐
      restriction (intertwiner E W d m j) (regRep E d (colOfMat W j d)) d m := by
  simpa [intertwiner,stepRect,subst_restriction,subst_regRep,subst_colOfMat] using
    rec_succ_vecCons (Γ := Γ) startRect stepRect j ![E,W,d,m]

theorem intertwiner_prefix_full (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] le j h) :
    Γ ⊢[PRAAx] integerRect (intertwiner E W d m j) d d ⋏
      le one (weight (intertwiner E W d m j) d) := by
  ipra_binduct_upto j using [subst_integerRect,subst_weight,subst_intertwiner]
  · ipra_rw [intertwiner_zero] using [subst_integerRect,subst_weight]
    exact .andI (integer_identity d) (le_congr (.eqRefl _) (weight_id d).eqSymm (le_refl one))
  · ipra_step [ih,hi] with [ord,iw,hm,hj] using
      [subst_orderData,subst_integerRect,subst_weight,subst_intertwiner]
    have r := integer_regular ord.andE₂.andE₁ (integer_column iw (lt_of_lt_of_le hi hj))
    ipra_rw [intertwiner_succ] using [subst_integerRect,subst_weight]
    exact restriction_full ih.andE₁ ih.andE₂ r hm

theorem intertwiner_full (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] integerRect (intertwiner E W d m h) d d ⋏
      le one (weight (intertwiner E W d m h) d) :=
  intertwiner_prefix_full ord iw hm (le_refl h)

#print axioms subst_intertwiner
#print axioms intertwiner_zero
#print axioms intertwiner_succ
#print axioms intertwiner_prefix_full
#print axioms intertwiner_full

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
