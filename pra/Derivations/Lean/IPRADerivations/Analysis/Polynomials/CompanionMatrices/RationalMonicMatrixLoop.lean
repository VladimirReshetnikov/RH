import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixEvaluation
import IPRADerivations.Core.Rec2Tactic

/-! # A chain of polynomial matrix actions in a monic quotient

At stage j the jth matrix maps a column of length W[j] to one of
length W[j+1]. Each step reduces its output to the fixed width m.
The initial column is passed through unchanged at stage zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def nextColumn : PTm 3 :=
  let a := fstT (sndT (var 2))
  let b := sndT (sndT (var 2))
  let W := fstT b
  step (fstT a) (sndT a) (entry (sndT b) (var 0))
    (entry W (succ (var 0))) (entry W (var 0)) (var 1)

def iterate (F m W A H j : PTm n) :=
  ap2 (rec2 (fstT (var 0)) nextColumn) j (pairT H (pairT (pairT F m) (pairT W A)))

ipra_subst iterate [subst_ap2,subst_pairT]

theorem iterate_zero (F m W A H : PTm n) : Γ ⊢[PRAAx] iterate F m W A H zero ≐ H := by
  ipra_rec2

theorem iterate_succ (F m W A H j : PTm n) :
    Γ ⊢[PRAAx] iterate F m W A H (succ j) ≐
      step F m (entry A j) (entry W (succ j)) (entry W j) (iterate F m W A H j) := by
  ipra_rec2 [nextColumn,subst_step,subst_entry]

theorem iterate_length (F m W A H j : PTm n) :
    Γ ⊢[PRAAx] length (iterate F m W A H (succ j)) ≐ entry W (succ j) :=
  (congrFst (iterate_succ F m W A H j)).eqTrans (step_length _ _ _ _ _ _)

theorem iterate_width (F m W A H j i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (entry W (succ j))) :
    Γ ⊢[PRAAx] length (entry (iterate F m W A H (succ j)) i) ≐ m :=
  (congrFst (entry_congr (iterate_succ F m W A H j) (.eqRefl i))).eqTrans
    (step_width _ _ _ _ _ _ _ hm hi)

#print axioms subst_iterate
#print axioms iterate_zero
#print axioms iterate_succ
#print axioms iterate_length
#print axioms iterate_width

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
