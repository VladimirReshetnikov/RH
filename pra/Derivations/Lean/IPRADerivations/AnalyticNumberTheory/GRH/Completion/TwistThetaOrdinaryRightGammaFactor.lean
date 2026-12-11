import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFineGammaFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature
import IPRADerivations.Core.OrderTactics

/-! The shared ordinary right-edge quadrature recovers the same late
Gamma factor observation that has the native strip lower bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightGammaFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerQuadraticKernelCompactName (lipschitz)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open TwistChoiceCount (gammaExponent)
open TwistThetaFineGammaFactor (referencePrecision rowClock factorClock piClock original_fine_gamma_factor)
open TwistThetaGammaFrozenCompact (tailIndex timeDenominator)
open TwistThetaGammaFrozenPiScale (numerator denominator)
open TwistThetaGammaStripChart (radius factorHeight factorGammaClock factorScaleClock factorSample factor_at_strip)
open TwistThetaOrdinaryRightGammaChart (phaseShift stripA stripD stripB gammaNumerator gammaDenominator
  strip_domain gamma_source phase_source phase_gamma_match)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactIndex (s h D j : PTm n) (B : ZT n) : PTm n :=
  tailIndex (referencePrecision s) (gammaNumerator D j B) (radius h) (gammaDenominator D) (num 4)

def phaseClock (s h E T : PTm n) : PTm n := rowClock s (radius h) E T

def eulerClock (s h E T : PTm n) : PTm n :=
  phaseClock s h E T+GaussianCompactRiemannName.precision (referencePrecision s) T

def frozenPiClock (s h D j E T x : PTm n) (B : ZT n) : PTm n :=
  piClock s (radius h) E T (gammaNumerator D j B) (radius h) (gammaDenominator D) (num 4) x

def factorQuery (s h D j : PTm n) (B : ZT n) : PTm n :=
  factorClock s (gammaNumerator D j B) (radius h) (gammaDenominator D) (num 4)+
    factorGammaClock h (stripA D) (stripD D) j (stripB B)+
    factorScaleClock h (stripA D) (stripD D) j (stripB B)

def factorObservation (s h D j : PTm n) (B : ZT n) : PTm n :=
  factorSample h (stripA D) (stripD D) j (stripB B) (factorQuery s h D j B) (factorQuery s h D j B)

abbrev eulerLipschitz (h E T k : PTm n) : PTm n :=
  lipschitz (radius h) E T (numerator k) (denominator k)

def eulerMesh (s h E T k : PTm n) : PTm n :=
  GaussianCompactRiemannName.mesh (referencePrecision s) (eulerLipschitz h E T k) T

/-- The original shared fine suffix compares to a late sample on the
actual Gamma chart, at that same sample's proved norm floor. -/
theorem ordinary_compact_factor (s h D j C W E T k p q M x : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one)
    (hE : Γ ⊢[PRAAx] le (timeDenominator (compactIndex s h D j B) (num 4) (radius h)) E)
    (hT : Γ ⊢[PRAAx] le (top (compactIndex s h D j B) (num 4) (radius h)) T)
    (hk : Γ ⊢[PRAAx] le (frozenPiClock s h D j E T x B) k)
    (hp : Γ ⊢[PRAAx] le (phaseClock s h E T) p)
    (hq : Γ ⊢[PRAAx] le (phaseClock s h E T) q)
    (hM : Γ ⊢[PRAAx] le one M) (hW : Γ ⊢[PRAAx] W ≐ M*eulerMesh s h E T k)
    (hMesh : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit (referencePrecision s)) W) : Γ ⊢[PRAAx]
    (distanceBounded (compactQuadrature C W E T (E*fineStart C W) j q x p (phaseShift D B) D)
      (factorObservation s h D j B) one (unit s) ⋏
      lower (factorObservation s h D j B) one (pw two (gammaExponent (factorHeight h)))) := by
  let w := gammaNumerator D j B
  let S := radius h
  let d := gammaDenominator D
  let g := factorQuery s h D j B
  let H := fineStart C W
  let N := eulerMesh s h E T k
  let r := eulerClock s h E T
  have hE₀ : Γ ⊢[PRAAx] le one E :=
    le_trans (TwistThetaGammaFrozenCompact.time_denominator_positive (compactIndex s h D j B) (num 4) S) hE
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hMult : Γ ⊢[PRAAx] le one (fact C*M) := Common.one_le_mul _ _ hFact hM
  have hH : Γ ⊢[PRAAx] H ≐ (fact C*M)*N :=
    (congrMul (.eqRefl (fact C)) hW).eqTrans (by ipra_ring)
  have pay : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit (referencePrecision s)) (E*H) :=
    le_trans hMesh (by ipra_le! with [hFact,hE₀] using [H,fineStart])
  have hg : Γ ⊢[PRAAx] le (factorClock s w S d (num 4)) g := by
    ipra_le! using [g,factorQuery,w,S,d]
  have sample := original_fine_gamma_factor s k p q r g (shifted (phaseShift D B) D) S D w S d (num 4)
    j E T H (fact C*M) x (phase_source h D E B hD hE₀ hB) (gamma_source h D j B hD hB hj)
    hj (phase_gamma_match D j B hD) hE hT hk hp hq
    (le_add_right _ _) (le_add_left _ _) hg hMult hH pay
  have domain := strip_domain h D B hD hB
  have hG : Γ ⊢[PRAAx] le (factorGammaClock h (stripA D) (stripD D) j (stripB B)) g := by
    ipra_le! using [g,factorQuery]
  have hS : Γ ⊢[PRAAx] le (factorScaleClock h (stripA D) (stripD D) j (stripB B)) g := by
    ipra_le! using [g,factorQuery]
  have floor := factor_at_strip h (stripA D) (stripD D) j (stripB B) g g
    domain.andE₁ domain.andE₂.andE₁ domain.andE₂.andE₂ hj hG hS
  exact .andI sample floor

#print axioms ordinary_compact_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightGammaFactor
