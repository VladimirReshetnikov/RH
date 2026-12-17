import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldFlagComparisons
import IPRADerivations.Core.EvalTactics

/-! # Decide the field character test at an adjacent pair of columns

The test is one equation. Read its two terms directly so the decision
uses exactly the retractions and the multiplier in the rank proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open RationalBlockMatrices (subst_subMat subst_hcatMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockRank (leftProjection traceTest subst_projection subst_scan)
open RationalBlockTriangular (subst_matNeg)
open RationalCharacterTest (testScale)
open RationalDivision (subst_subtract)
open RationalIntegerNormalization (subst_normalize)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_matMul subst_identityMat)
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalSupMetric (subst_denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B u j h : PTm n}

ipra_subst shearRows [subst_matMul]
ipra_subst projectedNext [subst_matMul,subst_nextRows]
ipra_subst testWeight [traceTest,subst_fstT,subst_scan,subst_matSub,subst_projectedNext,
  subst_upper,subst_lower]
ipra_subst characterTest [subst_denominatorOf,subst_subtract,subst_rootTrace,subst_scaleMat,
  testScale,subst_normalize,subst_zabs,numeratorOf]
ipra_subst probe [subst_characterTest,subst_shearRows,subst_testWeight,subst_upper,subst_lower]
ipra_subst fieldProbe [subst_probe,subst_projection,leftProjection,RationalInnerInverse.residual,
  subst_matSub,subst_identityMat,subst_matMul,subst_fstT,subst_scan,system,subst_subMat,
  subst_matNeg,subst_hcatMat]
ipra_subst fieldProbes [Syn.shift_subst,Syn.subst_shift,subst_fieldProbe]

private def equationBit : Fm PTm n → PTm n
  | .eq x y => eqb x y
  | _ => zero

private theorem subst_equationBit {k : ℕ} (σ : Fin n → PTm k) (φ : Fm PTm n) :
    Syn.subst σ (equationBit φ) = equationBit (Fm.subst φ σ) := by
  cases φ <;> simp only [equationBit,subst_eqb,Fm.subst,PTm.subst_zero]

def probeBit (A B u j h : PTm n) := equationBit (fieldProbe A B u j h)

ipra_subst probeBit [subst_equationBit,subst_fieldProbe]

theorem probe_bit_cases (A B u j h : PTm n) :
    Γ ⊢[PRAAx] (probeBit A B u j h ≐ zero) ⋎ (probeBit A B u j h ≐ one) :=
  Common.eqb_zero_or_one _ _

theorem probe_of_bit (ok : Γ ⊢[PRAAx] probeBit A B u j h ≐ one) :
    Γ ⊢[PRAAx] fieldProbe A B u j h :=
  Common.eq_of_eqb ok

theorem bit_of_probe (ok : Γ ⊢[PRAAx] fieldProbe A B u j h) :
    Γ ⊢[PRAAx] probeBit A B u j h ≐ one :=
  eqb_of_eq ok

#print axioms probe_bit_cases
#print axioms probe_of_bit
#print axioms bit_of_probe

end LeanProofs.IPRA.Analysis.RationalTailSystem
