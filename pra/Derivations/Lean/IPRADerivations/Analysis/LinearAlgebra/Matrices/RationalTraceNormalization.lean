import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceProjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # Recovering a normalization factor from matrix traces

When P has nonzero trace, any representation P = W / c forces
c to be nonzero and determines it up to rational equivalence. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalDivision (divide subst_divide divide_congr divide_multiply_right divide_self
  multiply_one_right rationalEq_of_eq rationalEq_trans rationalEq_recode reciprocal
  reciprocal_rationalEq_congr)
open RationalIntegralProjection (traceWeights)
open RationalLocalClearing (weightedSum)
open RationalLocalInversion (scaleMat scaleMat_reciprocal scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_scale matTrace_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_nonzero_divide nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P W c m : PTm n}

def traceFactor (P W m : PTm n) := divide (matTrace W m) (matTrace P m)

ipra_subst traceFactor [subst_divide,subst_matTrace]

theorem trace_factor (nz : Γ ⊢[PRAAx] nonzero (matTrace P m))
    (eq : Γ ⊢[PRAAx] matEq P (scaleMat (reciprocal c) W m m) m m) :
    Γ ⊢[PRAAx] nonzero c ⋏ rationalEq (traceFactor P W m) c := by
  have h : Γ ⊢[PRAAx] matTrace P m ≐ divide (matTrace W m) c :=
    (matTrace_congr_matEq eq).eqTrans ((matTrace_scale _ _ _).eqTrans (multiply_commutative _ _))
  have hc := (nonzero_of_nonzero_divide (nonzero_of_rationalEq nz (rationalEq_of_eq h.eqSymm))).andE₂
  have t := (matTrace_congr_matEq (scaleMat_reciprocal hc eq)).eqSymm.eqTrans (matTrace_scale _ _ _)
  refine .andI hc (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode c))
  exact (divide_congr t (.eqRefl _)).eqTrans ((divide_multiply_right _ _ _).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) (divide_self _ nz)).eqTrans (multiply_one_right _)))

theorem normalize_trace_expansion {U D : PTm 2} {M k N y x : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (matTrace P m))
    (eq : Γ ⊢[PRAAx] traceExpansion U D P M c m k N y x) :
    let b := traceFactor P (weightedSum U (traceWeights D M k N x) m N y) m
    Γ ⊢[PRAAx] nonzero b ⋏ traceExpansion U D P M b m k N y x := by
  intro b
  have h := trace_factor nz eq
  have hb := nonzero_of_rationalEq h.andE₁ h.andE₂
  have e := reciprocal_rationalEq_congr hb h.andE₂
  exact .andI hb (matEq_trans eq (scaleMat_congr_matEq (rationalEq_of_eq e.eqSymm)
    (matEq_refl _ _ _)))

#print axioms trace_factor
#print axioms normalize_trace_expansion

end LeanProofs.IPRA.Analysis.RationalCyclicAction
