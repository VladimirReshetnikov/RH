import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixPrecision

/-! # A common root tolerance for a sequence of reductions

Sum the individual demands computed from the same backward schedule.
An extra unit makes the denominator positive even at length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reductionDemand (F m W A H R t D j : PTm n) :=
  stepDemand F m (entry A j) (entry W (succ j)) (entry W j) (iterate F m W A H j) R
    (two*loopPrecision F m W A H R t D (succ j))

ipra_subst reductionDemand [subst_stepDemand,subst_entry,subst_iterate,subst_loopPrecision,two,one]

private def reductionBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  reductionDemand (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def loopDemand (F m W A H R t D : PTm n) :=
  succ (ap2 (sumF reductionBody) t
    (pairT (pairT (pairT F m) (pairT W A)) (pairT (pairT H R) (pairT t D))))

ipra_subst loopDemand [subst_ap2,subst_pairT]

theorem loopDemand_pos (F m W A H R t D : PTm n) :
    Γ ⊢[PRAAx] le one (loopDemand F m W A H R t D) := Common.one_le_succ _

theorem reduction_le (F m W A H R t D j : PTm n) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] le (reductionDemand F m W A H R t D j) (loopDemand F m W A H R t D) := by
  refine le_trans ?_ (le_succ_self _)
  refine le_congr ?_ (.eqRefl _) (sum_term_le reductionBody hj)
  ipra_eval! [reductionBody,subst_reductionDemand]

#print axioms subst_reductionDemand
#print axioms subst_loopDemand
#print axioms loopDemand_pos
#print axioms reduction_le

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
