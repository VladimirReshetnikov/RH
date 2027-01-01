import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixLoop
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixPerturbation
import IPRADerivations.Foundations.BackwardIteration

/-! # Precision for a chain of polynomial matrices

Compute the coefficient lists forwards, then the required precision
backwards. The tolerance at an edge depends on the polynomials already
computed at its source and the tolerance needed at its target. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.BackwardIteration (need subst_need need_step need_end need_positive
  preservesPositive_of_rule)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def precisionBody : PTm 3 :=
  let a := fstT (var 2)
  let b := fstT (sndT (var 2))
  let c := sndT (sndT (var 2))
  let v := iterate (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 0)
  stepPrecision (entry (sndT b) (var 0)) (entry (fstT b) (succ (var 0))) (entry (fstT b) (var 0))
    v (sndT a) (sndT c) (var 1)

def loopPrecision (F m W A H R t D j : PTm n) :=
  need precisionBody (pairT (pairT F m) (pairT (pairT W A) (pairT H R))) t D j

ipra_subst loopPrecision [subst_need,subst_pairT]

theorem precision_end (F m W A H R t D : PTm n) :
    Γ ⊢[PRAAx] loopPrecision F m W A H R t D t ≐ D := need_end _ _ _ _

theorem precision_step (F m W A H R t D j : PTm n) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] loopPrecision F m W A H R t D j ≐
      stepPrecision (entry A j) (entry W (succ j)) (entry W j) (iterate F m W A H j) m R
        (loopPrecision F m W A H R t D (succ j)) := by
  refine (need_step _ _ _ _ _ hj).eqTrans ?_
  unfold loopPrecision
  ipra_eval! [precisionBody,subst_stepPrecision,subst_iterate,subst_entry]

theorem loopPrecision_pos (F m W A H R t D j : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (loopPrecision F m W A H R t D j) := by
  apply need_positive _ _ _ _ _ hd
  apply preservesPositive_of_rule
  intro l Δ i d y h
  simp only [inst3,precisionBody,subst_stepPrecision,subst_iterate,subst_entry,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact stepPrecision_pos _ _ _ _ _ _ _ h

#print axioms subst_loopPrecision
#print axioms precision_end
#print axioms precision_step
#print axioms loopPrecision_pos

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
