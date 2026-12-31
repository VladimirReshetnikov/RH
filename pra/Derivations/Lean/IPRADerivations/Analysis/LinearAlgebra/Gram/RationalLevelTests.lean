import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportTests

/-! # Bounded syntax for the two local levels -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_of_prime prime_of_isP)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RationalMatrixAlgebra (matMul)
open RationalSlicedFrame (modAtB formula_modAtB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowMarksB (L V : PTm 2) (m D z γ t u : PTm n) : BFm n :=
  let s := fun a : PTm n => Syn.shift a
  let y := inst2 V (var 0) (sndT (s z))
  let p := fstT y
  let r := fstT (sndT y)
  let J := sndT (sndT y)
  let A := changeAt L p (s m) (s D) (s γ) (s t) (s u)
  .all (fstT z) (.imp (.eq (isP p) one) (modAtB p one (matMul J A r (s m) (s m)) J r (s m)))

theorem formula_rowMarksB (L V : PTm 2) (m D z γ t u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (rowMarksB L V m D z γ t u)) (rowMarks L V m D z γ t u) := by
  simp only [rowMarksB,formula,formula_modAtB,Syn.shift,subst_fstT]
  exact .iffAll (.iffImp (.iffRefl _) (.iffImp
    (.iffI (.impI (prime_of_isP .hyp0)) (.impI (isP_of_prime .hyp0))) (.iffRefl _)))

def acceptsB (F : TransportLevel) (L : PTm 2) (E a H U h D z γ t u : PTm n) : BFm n :=
  match F with
  | .principal => sendsB L E a H U h D z γ t u
  | .rows V => .and (sendsB L E a H U h D zero γ t u) (rowMarksB L V (U*h) D z γ t u)

theorem formula_acceptsB (F : TransportLevel) (L : PTm 2) (E a H U h D z γ t u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (acceptsB F L E a H U h D z γ t u))
      (accepts F L E a H U h D z γ t u) := by
  cases F with
  | principal => exact formula_sendsB L E a H U h D z γ t u
  | rows V =>
    exact .iffAnd (formula_sendsB L E a H U h D zero γ t u) (formula_rowMarksB L V (U*h) D z γ t u)

#print axioms formula_rowMarksB
#print axioms formula_acceptsB

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
