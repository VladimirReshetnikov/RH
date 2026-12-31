import IPRADerivations.Algebra.QuadraticPrincipalUnit
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerConductor
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSplit

/-! # Two evaluations of a quadratic cyclotomic column

Assume Q divides T^l and the norm of η is invertible modulo Q.
At the nilpotent root test the different times the input. At the
complementary root test the input itself. The matrix uses conductor
k+1, which can have a different valuation from Q. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (unit_column)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (leftRow rightRow args returnExponent return_column integral_condition power_conductor)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (rootColumn complementZero split_image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_branches (f g : ZB) (k T Q D l x : PTm n) (η : QT n)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd Q D ≐ one) (ht : Γ ⊢[PRAAx] dvd Q (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T Q x η))
      (dividesProduct (rootColumn f g) (succ k) (pairT (root T l) x) Q ⋏
        complementZero f g (rank k) Q (root T l) x) := by
  have u := fun i => unit_column (leftRow f g) (rightRow f g) _ _ η Q D (rank k)
    (args T i x) hq hn hc
  have d := unit_column (applyDifferent f) (applyDifferent g) _ _ η Q D (rank k)
    (differentArgs k x) hq hn hc
  have e := split_image GaussianSignedAction.row f g (rank k) (differentMatrix k) T Q l x hq ht
  have b := ZB.testDiv_join (applyDifferent f) (applyDifferent g) (rank k) (rank k)
    (differentArgs k x) (differentArgs k x) Q hq
  refine (split_iff f g k T Q x η hq).iffTrans (Prf.iffTrans (.iffAnd ?_ (d.iffTrans b))
    (e.iffTrans (.iffAnd (different_column (rootColumn f g) k (pairT (root T l) x) Q hq) (.iffRefl _))))
  refine .iffI ?_ ?_
  · ipra_enter_only [h]
    exact power_conductor f g _ T _ l _ x hq.wk ht.wk ((u (returnExponent T Q)).wk.iffMp h)
  · ipra_enter_only [h]
    exact return_column f g _ _ _ _ l η hq.wk
      ((u l).wk.iffMpr ((integral_condition f g _ T _ l x hq.wk).iffMpr h))

#print axioms split_branches

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
