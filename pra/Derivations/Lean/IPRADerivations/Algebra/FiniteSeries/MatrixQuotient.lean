import IPRADerivations.Algebra.FiniteSeries.EvaluationDivisibility
import IPRADerivations.Algebra.FiniteSeries.MatrixRowProgram

/-! # Compute the degree quotients of a series evaluated at each matrix row -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def matrixQuotientBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  let Z := networkForm (fstT u) (sndT u) (fstT v) (sndT v) (fstT a) (sndT a) (fstT b) (var 0)
  let Y := evalJet (fstT u) (sndT u) (fstT v) (sndT v) (fstT a) (wordLength (fstT a) (sndT a))
    Z (sndT (sndT b))
  quotientWords (fstT (sndT b)) (sndT u) (fstT a) (sndT a) Y

theorem matrix_quotient_at (q F R S d L M p A i : PTm n) :
    let Z := networkForm q F R S d L M i
    let x := tripleData q F R S d L M (pairT p A)
    Γ ⊢[PRAAx] inst2 matrixQuotientBody i x ≐
      quotientWords p F d L (evalJet q F R S d (wordLength d L) Z A) := by
  ipra_eval [matrixQuotientBody,tripleData,subst_quotientWords,subst_evalJet,subst_wordLength,subst_networkForm]

#print axioms matrix_quotient_at

end LeanProofs.IPRA.Algebra.FiniteSeries
