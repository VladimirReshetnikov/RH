import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalProductRatios

/-! Compare a positive rational multiple of an absolute value with a
rational ceiling. Increasing the absolute factor gives a sufficient test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V x y : PTm n}

def absoluteCap (A B x U V : PTm n) :=
  le (A*zabs (numeratorOf x)*V) (U*(B*denominatorOf x))

theorem cap_mono (ha : Γ ⊢[PRAAx] le (absCross x y) (absCross y x))
    (h : Γ ⊢[PRAAx] absoluteCap A B y U V) : Γ ⊢[PRAAx] absoluteCap A B x U V := by
  unfold absoluteCap at h ⊢
  unfold absCross at ha
  apply Common.mul_cancel_le (RationalNormalForm.denominator_positive y)
  ipra_le 𝔞 (A*V)*sl ha + 𝔞 (denominatorOf x)*sl h

#print axioms cap_mono

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
