import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCeiling

/-! One approximation by the paired completion product suffices for
the exact determinant inequality. Its precision is computed from
the rational determinant and the chosen height, independently of
the approximating rows. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSlackRemoval (precision slack power_positive slack_removal_at)
open GaussianScalarDeterminant (scalarDet)
open TerminalCompletionExponential (completionExponent)
open TerminalCompletionCeilingHeight (ceilingClock ceiling_clock_paid)
open TerminalCompletionCeilingLogarithm (paid_ceiling_logarithm_order)
open TerminalCrossProduct (conditions product bound)

namespace TerminalCrossNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem estimate (x y U V D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one D)
    (cap : Γ ⊢[PRAAx] bounded y U V) :
    Γ ⊢[PRAAx] bounded x (U*D+one*V) (V*D) := by
  ipra_metric_chain [near, cap]

theorem exact_bound (x y U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V)
    (near : Γ ⊢[PRAAx] distanceBounded x y one (pw two (precision x U V one)))
    (cap : Γ ⊢[PRAAx] bounded y U V) :
    Γ ⊢[PRAAx] bounded x U V :=
  slack_removal_at x U V one hV (estimate x y U V _ hV (power_positive _) near cap)

end TerminalCrossNorm

namespace TerminalOrbitCeiling.Data

variable {Γ : List (Fm PTm 1)} (z : Data)

def clock := ceilingClock z.denominator z.exponent
def top := TerminalCrossCeiling.numerator z.denominator z.clock z.exponent
def bottom := TerminalCrossCeiling.denominator z.denominator z.clock z.exponent

theorem positive (hD : Γ ⊢[PRAAx] le one z.denominator) : Γ ⊢[PRAAx] le one z.bottom :=
  (paid_ceiling_logarithm_order z.denominator one z.clock z.exponent hD
    (ceiling_clock_paid _ _)).andE₁.andE₂

def productQuery := precision (scalarDet z.matrix z.degree) z.height.upperNum z.height.upperDen one

theorem determinant_of_product (T c b N k r : PTm 1) (a e : ZT 1)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one z.denominator)
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) z.exponent)
    (h : Γ ⊢[PRAAx] conditions T c b N k r z.denominator z.degree a e)
    (near : Γ ⊢[PRAAx] distanceBounded (scalarDet z.matrix z.degree)
      (product T c b N k z.degree) one (pw two z.productQuery)) :
    Γ ⊢[PRAAx] z.determinant := by
  have hp := z.positive hD
  exact TerminalCrossNorm.exact_bound _ _ _ _ (pw_one_le hp z.degree) near
    (bound T c b N k r z.denominator z.clock z.degree a e z.exponent hb hc hr hD hp hv h)

#print axioms TerminalCrossNorm.exact_bound
#print axioms determinant_of_product

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
