import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGlobalIdealTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalizedChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalizedRows

/-! # A single rational isometry satisfying all localized tests

The same γ serves at all primes. Both integrality and membership
in the level ideal can be expressed with denominators outside
the prime ideal under consideration. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalDoubleCoset (sends isometry subst_isometry localizedChange subst_localizedChange
  isometricPoint subst_isometricPoint sends_iff_localized)
open RationalIntegralRepresentation (orderData subst_orderData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localizedClass (L : PTm 2) (E a H U h d A C t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex ((isometry (s E) (s a) (s H) (s U) (s h) (var 0) ⋏
    localizedChange L (s E) (s a) (s U) (s h) (s d) (var 0) (s t) (s u)) ⋏
    localizedRows L (s E) (s a) (s U) (s h) (s A) (s C) (s d) (var 0) (s t) (s u))

ipra_subst localizedClass [subst_isometry,subst_localizedChange,subst_localizedRows]

theorem localized_class {L : PTm 2} {E a b H U h d A C t u : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a h b) (hu : Γ ⊢[PRAAx] le one U)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h d u) :
    Γ ⊢[PRAAx] Fm.iff (globalClass L E a H U h d A C t u)
      (localizedClass L E a H U h d A C t u) := by
  unfold globalClass localizedClass
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [ord,hu,l,r] using [subst_orderData,subst_isometricPoint]
  refine Prf.iffTrans ?_ (.iffAnd (sends_iff_localized ord l r) (.iffRefl _))
  refine .iffAndUnder ?_
  exact globalRows_iff_localized ord.wk hu.wk Prf.hyp0.andE₂.andE₁

#print axioms subst_localizedClass
#print axioms localized_class

end LeanProofs.IPRA.Analysis.RationalNormRows
