import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFit
import IPRADerivations.Core.OffsetOrder

/-! # The residual of the fit to positive powers

Choose a prefix ending at a plateau of stride two. The residual E
of the identity has zero trace against every positive power through
N+2. Thus EA² has zero trace against the identity and every matrix
in the fitting list, including the fit itself. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalCyclicAction (power subst_power power_succ power_zero)
open RationalDivision (subtract_self subtract_congr)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_sub matTrace_zero
  matSub subst_matSub matMul_sub_left matMul_sub_right subst_matTrace)
open RationalMetricTraceInequalities (selfAdjoint selfAdjoint_id selfAdjoint_sub)
open RationalOperatorColumns (traceAgreement traceAgreement_at subst_traceAgreement plateau subst_plateau
  plateau_le extend_tests project_agreement)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G U m N i : PTm n}

def length (A m : PTm n) := plateau (powers true) m two (pairT A m)
def part (G A m : PTm n) := fit true G A (identityMat m) m (length A m)
def residual (G A m : PTm n) := matSub (identityMat m) (part G A m) m m
def squareTest (U A m : PTm n) := matMul (matSub (identityMat m) U m m) (matMul A A m m m) m m m

ipra_subst length [subst_plateau,subst_pairT]
ipra_subst part [subst_fit,subst_identityMat,subst_length]
ipra_subst residual [subst_matSub,subst_identityMat,subst_part]
ipra_subst squareTest [subst_matMul,subst_matSub,subst_identityMat]

theorem length_le (A m : PTm n) : Γ ⊢[PRAAx] le (length A m) ((m*m)*two) :=
  plateau_le _ _ _ _

theorem residual_selfAdjoint (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (residual G A m) m :=
  selfAdjoint_sub (selfAdjoint_id G m) (fit_selfAdjoint true _ _ h)

theorem part_agrees (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] traceAgreement (powers true) (part G A m) (identityMat m) m (length A m+two) (pairT A m) :=
  extend_tests two (fit_agrees true (identityMat m) (length A m) gs gp h)

theorem residual_moment
    (h : Γ ⊢[PRAAx] traceAgreement (powers true) U (identityMat m) m N (pairT A m))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matTrace (matMul (matSub (identityMat m) U m m) (power A m (succ i)) m m m) m ≐
      scalarZero := by
  have e := positive_moment_at h hi
  refine (matTrace_congr_matEq (matMul_sub_left _ _ _ _ _ _)).eqTrans ((matTrace_sub _ _ _).eqTrans ?_)
  exact (subtract_congr (.eqRefl _) e).eqTrans (subtract_self _)

theorem squareTest_zero
    (h : Γ ⊢[PRAAx] traceAgreement (powers true) U (identityMat m) m (N+two) (pairT A m)) :
    Γ ⊢[PRAAx] matTrace (squareTest U A m) m ≐ scalarZero := by
  have b : Γ ⊢[PRAAx] lt one (N+two) := le_add_left two N
  have t := residual_moment h b
  have e : Γ ⊢[PRAAx] matEq (power A m (succ one)) (matMul A A m m m) m m := by
    change Γ ⊢[PRAAx] matEq (power A m (succ (succ zero))) _ _ _
    ipra_rw [power_succ,power_succ,power_zero] using [subst_matEq,subst_matMul]
    exact matMul_congr_right _ _ _ _ (matMul_id_right _ _ _)
  exact (matTrace_congr_matEq (matMul_congr_right _ _ _ _ e)).eqSymm.eqTrans t

theorem squareTest_at
    (h : Γ ⊢[PRAAx] traceAgreement (powers true) U (identityMat m) m (N+two) (pairT A m))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matTrace (matMul (squareTest U A m) (power A m (succ i)) m m m) m ≐ scalarZero := by
  have b : Γ ⊢[PRAAx] lt (succ (succ i)) (N+two) :=
    lt_congr (by ipra_ring) (add_comm _ _) (Order.add_lt_add_left two hi)
  have t := residual_moment h b
  ipra_rw [power_succ,power_succ] at t using [subst_matTrace,subst_matMul]
  refine Prf.eqTrans (matTrace_congr_matEq ?_) t
  unfold squareTest
  ipra_mat_mul

theorem squareTest_agrees
    (h : Γ ⊢[PRAAx] traceAgreement (powers true) U (identityMat m) m (N+two) (pairT A m)) :
    Γ ⊢[PRAAx] traceAgreement (powers true) (squareTest U A m) (zeroMat m m) m N (pairT A m) := by
  dsimp only [traceAgreement]
  ipra_enter [hi] with [h] using [subst_traceAgreement,subst_matTrace,subst_matMul,subst_squareTest,
    subst_zeroMat,subst_identityMat,subst_inst2,subst_pairT]
  ipra_rw [positive_at] using [subst_matTrace,subst_matMul]
  exact (squareTest_at h hi).eqTrans
    ((matTrace_congr_matEq (matMul_zero_left _ _ _ _)).eqTrans (matTrace_zero _)).eqSymm

theorem squareTest_residual (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] matTrace (matMul (squareTest (part G A m) A m) (residual G A m) m m m) m ≐
      scalarZero := by
  have e := part_agrees gs gp h
  have t := project_agreement G (identityMat m) (squareTest_agrees e)
  have zero := t.eqTrans ((matTrace_congr_matEq (matMul_zero_left _ _ _ _)).eqTrans (matTrace_zero _))
  refine (matTrace_congr_matEq (matMul_sub_right _ _ _ _ _ _)).eqTrans ((matTrace_sub _ _ _).eqTrans ?_)
  exact (subtract_congr ((matTrace_congr_matEq (matMul_id_right _ _ _)).eqTrans (squareTest_zero e))
    zero).eqTrans (subtract_self _)

#print axioms length_le
#print axioms part_agrees
#print axioms residual_moment
#print axioms squareTest_residual

end LeanProofs.IPRA.Analysis.RationalPowerFit
