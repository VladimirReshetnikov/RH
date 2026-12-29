import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelPolynomial

/-! # Trace comparison on the polynomial kernel projector

To test a residual against two matrices, compare their traces
against powers through the computed prefix length, including
degree zero. The length depends only on the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalCyclicAction (power power_zero commutes)
open RationalIndependentColumns (commute_complement)
open RationalDivision (subtract_congr)
open RationalEqualizerTrace (sameMoments subst_sameMoments sameMoments_at moment)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_sub
  matMul_sub_right)
open RationalOperatorColumns (traceAgreement project_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y m N : PTm n}

theorem positive_agreement
    (h : Γ ⊢[PRAAx] sameMoments A X Y m (succ N)) :
    Γ ⊢[PRAAx] traceAgreement (powers true) X Y m N (pairT A m) := by
  dsimp only [traceAgreement]
  ipra_enter [hi] with [h] using [subst_matTrace,subst_matMul,subst_inst2,subst_pairT,subst_sameMoments]
  ipra_rw [positive_at] using [subst_matTrace,subst_matMul]
  exact sameMoments_at h (Order.succ_le_succ hi)

theorem at_identity
    (h : Γ ⊢[PRAAx] sameMoments A X Y m (succ N)) :
    Γ ⊢[PRAAx] matTrace (matMul X (identityMat m) m m m) m ≐
      matTrace (matMul Y (identityMat m) m m m) m := by
  have e := sameMoments_at h (Order.lt_succ_of_le (zero_le _))
  unfold moment at e
  ipra_rw [power_zero] at e using [subst_matTrace,subst_matMul]
  exact e

theorem residual_trace (G : PTm n)
    (h : Γ ⊢[PRAAx] sameMoments A X Y m (succ (length A m))) :
    Γ ⊢[PRAAx] matTrace (matMul X (residual G A m) m m m) m ≐
      matTrace (matMul Y (residual G A m) m m m) m := by
  have q := project_agreement G (identityMat m) (positive_agreement h)
  have sub (B : PTm n) := (matTrace_congr_matEq (Γ := Γ)
    (matMul_sub_right B (identityMat m) (part G A m) m m m)).eqTrans (matTrace_sub _ _ _)
  exact (sub X).eqTrans ((subtract_congr (at_identity h) q).eqTrans (sub Y).eqSymm)

theorem residual_commutes (G : PTm n) (h : Γ ⊢[PRAAx] commutes X A m) :
    Γ ⊢[PRAAx] commutes X (residual G A m) m :=
  commute_complement (fit_commutes true G (identityMat m) (length A m) h)

#print axioms positive_agreement
#print axioms at_identity
#print axioms residual_trace
#print axioms residual_commutes

end LeanProofs.IPRA.Analysis.RationalPowerFit
