import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFiniteTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryTests
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowBits
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.BoundedPrimeTests

/-! # Bounded tests for rational changes of local representatives -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (allPrimeB formula_allPrimeB)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RationalMatrixAlgebra (identityMat)
open RationalSlicedFrame (integralRectB formula_integralRectB modAtB formula_modAtB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralThroughB (L : PTm 2) (m D γ t u B : PTm n) : BFm n :=
  let s := fun x : PTm n => Syn.shift x
  allPrimeB B (integralRectB (var 0) (changeAt L (var 0) (s m) (s D) (s γ) (s t) (s u)) (s m) (s m))

theorem formula_integralThroughB (L : PTm 2) (m D γ t u B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (integralThroughB L m D γ t u B)) (integralThrough L m D γ t u B) :=
  formula_allPrimeB B (formula_integralRectB _ _ _ _)

def principalChangeB (L : PTm 2) (m D K γ t u : PTm n) : BFm n :=
  let s := fun x : PTm n => Syn.shift x
  allPrimeB K (modAtB (var 0) (val (var 0) (s K))
    (changeAt L (var 0) (s m) (s D) (s γ) (s t) (s u)) (identityMat (s m)) (s m) (s m))

theorem formula_principalChangeB (L : PTm 2) (m D K γ t u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (principalChangeB L m D K γ t u)) (principalChange L m D K γ t u) :=
  formula_allPrimeB K (formula_modAtB _ _ _ _ _ _)

def sendsB (L : PTm 2) (E a H U h D K γ t u : PTm n) : BFm n :=
  .and (isometryB E a H U h γ) (.and (integralThroughB L (U*h) D γ t u (D+succ γ))
    (principalChangeB L (U*h) D K γ t u))

theorem formula_sendsB (L : PTm 2) (E a H U h D K γ t u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (sendsB L E a H U h D K γ t u)) (sends L E a H U h D K γ t u) := by
  rw [sendsB,formula,formula_isometryB,formula]
  exact .iffAnd (.iffRefl _) (.iffAnd (formula_integralThroughB _ _ _ _ _ _ _)
    (formula_principalChangeB _ _ _ _ _ _ _))

#print axioms formula_integralThroughB
#print axioms formula_principalChangeB
#print axioms formula_sendsB

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
