import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling
import IPRADerivations.AnalyticNumberTheory.Robin.Names.RobinLogWidth
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! # A common precision for signed rational logarithms

A common upper bound on binary exponents lets several ratios use
one truncation order. Each enclosure has width at most one unit
at the requested integer scale. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval (eb hiN hiD loN loD c3)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogWidth (lo_hi_width prec_bound)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGamma (Pv)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b e : PTm n}

def precision (D e : PTm n) := binaryLength D + e + num 4

def exponentBound (a b : PTm n) := eb a b + eb b a

private theorem rescale_width {T Q D L H B : PTm n} (hp : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] le (Q*D) T) (w : Γ ⊢[PRAAx] le (T*H) (T*L + Q*B)) :
    Γ ⊢[PRAAx] le (D*H) (D*L+B) := by
  apply mul_le_cancel_at (Common.pos_of_one_le hp)
  ipra_le 𝔞 D*sl w + 𝔞 B*sl h

theorem precision_width (D : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b a) (he : Γ ⊢[PRAAx] le (eb a b) e) :
    let K := precision D e
    Γ ⊢[PRAAx] le (D * (hiN a b K * loD a b K))
      (D * (loN a b K * hiD a b K) + hiD a b K * loD a b K) := by
  intro K
  let T := num 4 * succ (two * K) * Pv K c3
  have hd : Γ ⊢[PRAAx] le D (pw two (binaryLength D)) := (binary_length_correct D).andE₁
  have h : Γ ⊢[PRAAx] le (num 9 * succ (eb a b) * D) T := by
    refine le_trans ?_ (prec_bound (binaryLength D) e)
    ipra_le 9*𝔞 (succ (eb a b))*sl hd + 9*𝔞 (pw two (binaryLength D))*sl he
  have hp : Γ ⊢[PRAAx] le one T :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 4) _ (by ipra_le!) (Common.one_le_succ _))
      (pw_one_le (show Γ ⊢[PRAAx] le one c3 by ipra_le!) _)
  exact rescale_width hp h (lo_hi_width hb hab K)

#print axioms precision_width

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
