import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindow
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PiTheta
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda

/-! # A prime lower bound for the difference of two smoothed Mangoldt terms

Use the same mesh and denominator twice. After multiplying by `X Y`,
the difference pays for `width X Y j` copies of the harmonic logarithm
of every prime `j`. Arbitrary natural factors `a` and `b` allow a common
normalization and a local progression or character weight. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open Harmonic (S)
open HarmonicChebyshev (wt wt_at)
open HarmonicLambda (lam_d0)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open WeightedMangoldt (Lam)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The harmonic prime term is a lower bound even at `j = 0`.
At that index the Mangoldt weight vanishes. No lower bound on the
mesh, the factorial horizon or the character weight is needed. -/
theorem prime_difference (X Y j M F a b : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) (hjy : Γ ⊢[PRAAx] le j Y) :
    let L := Lam wt j (pairT M F)
    let u := monus (S (M*j) F) (S M F)
    Γ ⊢[PRAAx] le (fact X*fact Y*(a*isP j*b*width X Y j*u) +
      a*Y*fact Y*(b*L*clipped X j)) (a*X*fact X*(b*L*clipped Y j)) := by
  intro L u
  have prime : Γ ⊢[PRAAx] le (isP j*u) L :=
    le_congr (congrMul (.eqRefl _) (wt_at j M F)) (.eqRefl _) (PiTheta.th_pt j (pairT M F))
  have bound : Γ ⊢[PRAAx] le (L*(fact X*fact Y*width X Y j + Y*fact Y*clipped X j))
      (L*(X*fact X*clipped Y j)) := by
    ipra_cases (zero_or_succ j) as [z,pos] with [hx,hxy,hjy]
    · have gone := lam_d0 wt (y := pairT M F) z
      exact le_congr ((congrMul gone (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _)
    · exact mul_le_mul_left L (bracket X Y j hx hxy (Common.one_le_of_pos pos) hjy).andE₁
  ipra_le 𝔞 (a*b)*sl bound + 𝔞 (fact X*fact Y*a*b*width X Y j)*sl prime

#print axioms prime_difference

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
