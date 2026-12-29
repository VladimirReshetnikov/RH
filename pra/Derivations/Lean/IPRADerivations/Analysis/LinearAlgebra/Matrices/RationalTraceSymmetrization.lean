import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointMixedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveTraces
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # Self-adjoint tests for arbitrary rational power traces

Symmetrize each power after taking it. The trace against any
self-adjoint matrix is doubled. In particular a comparison of the
self-adjoint tests recovers the original rational projected traces. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE_congr reflexive)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (power subst_power projectedTrace trace_code_eq)
open RationalDivision (multiply_one_left)
open RationalEnergyComparison (cancel_double)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixTraceAndProjectors (matTrace matTrace_add matTrace_well_formed matTrace_congr_matEq)
open RationalNormalForm (normalize_fixed_point)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y m r : PTm n}

def adjointSum (G U m : PTm n) := matAdd U (rectMetricAdjoint G G U m m) m m

def powerTest (G B m i : PTm n) := adjointSum G (power B m i) m

ipra_subst adjointSum [subst_matAdd,subst_rectMetricAdjoint]
ipra_subst powerTest [subst_adjointSum,subst_power]

theorem selfAdjoint_adjointSum (U : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] selfAdjoint G (adjointSum G U m) m := by
  have a := rectMetricAdjoint_pair G G U m m (symmetric_positive_nonzero G m gs gp)
  unfold selfAdjoint adjointSum
  ipra_mat_expr [a,adjoint_pair_flip gs gs a]

theorem trace_adjointSum (U : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hx : Γ ⊢[PRAAx] selfAdjoint G X m) :
    let t := matTrace (matMul U X m m m) m
    Γ ⊢[PRAAx] matTrace (matMul (adjointSum G U m) X m m m) m ≐ add t t := by
  have a : Γ ⊢[PRAAx] scaledAdjoint G U (rectMetricAdjoint G G U m m) scalarOne m :=
    matEq_trans (rectMetricAdjoint_pair G G U m m (symmetric_positive_nonzero G m gs gp))
      (matEq_symm (scaleMat_one _ _ _))
  have e := (scaledAdjoint_trace gs gp hx a).eqTrans
    ((multiply_one_left _).eqTrans (normalize_fixed_point _ (matTrace_well_formed _ _)))
  exact ipra_chain [matTrace_congr_matEq (matMul_add_left _ _ _ _ _ _),
    matTrace_add _ _ _, add_congr (.eqRefl _) e]

theorem projectedTrace_of_powerTest {B C i : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (hx : Γ ⊢[PRAAx] selfAdjoint G X m) (hy : Γ ⊢[PRAAx] selfAdjoint H Y r)
    (h : Γ ⊢[PRAAx] matTrace (matMul (powerTest G B m i) X m m m) m ≐
      matTrace (matMul (powerTest H C r i) Y r r r) r) :
    Γ ⊢[PRAAx] projectedTrace B X m i ≐ projectedTrace C Y r i := by
  have e := (trace_adjointSum (power B m i) gs gp hx).eqSymm.eqTrans
    (h.eqTrans (trace_adjointSum (power C r i) hs hp hy))
  exact trace_code_eq (RationalArgmin.antisymm
    (cancel_double (rationalLE_congr (.eqRefl _) e (reflexive _)))
    (cancel_double (rationalLE_congr (.eqRefl _) e.eqSymm (reflexive _))))

#print axioms selfAdjoint_adjointSum
#print axioms trace_adjointSum
#print axioms projectedTrace_of_powerTest

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
