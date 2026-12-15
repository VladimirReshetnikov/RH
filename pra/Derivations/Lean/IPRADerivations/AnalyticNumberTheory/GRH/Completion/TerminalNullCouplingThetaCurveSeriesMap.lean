import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuadraticMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedThetaAddition
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Algebra.DividedPowers.CurveThetaWeightsMap

/-! # Transport the cleared curve series to the extension

Map the two factors before rescaling. For the theta factor the
logarithmic derivative starts with zero in both coefficient rings. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_translated_t (φ : PTm 2) (p k D R S J r s x d a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    let q := pw p k
    Γ ⊢[PRAAx] jetMap φ (succ d) x
        (sequence readT (succ d) (clearedCurve p k D R S a (coeffZero q D) d)) ≐
      sequence readT (succ d) (clearedCurve p k J r s (inst2 φ a x) (coeffZero q J) d) := by
  intro q
  let A := curveHistory q D R S a (coeffZero q D) d
  let B := curveHistory q J r s (inst2 φ a x) (coeffZero q J) d
  refine (jet_map_congr φ _ _ (derivative_map_T p k D d A).eqSymm).eqTrans ?_
  exact (jet_map_curve_weights_t φ derivativeFactor q D R S J r s x a (coeffZero q D)
    (coeffZero q J) d (pairT p k) hq hD hR hJ hr hom hom.andE₁).eqTrans (derivative_map_T p k J d B)

theorem jet_map_curve_series (φ : PTm 2) (p k D R S J r s x X d a h : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (curveSeries p k D R S X d a h) ≐
      curveSeries p k J r s (inst2 φ X x) d (inst2 φ a x) (inst2 φ h x) := by
  refine (jet_map_rescale φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_rescale_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_mul φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (jet_map_translated_t φ p k D R S J r s x d a hq hD hR hJ hr hom)
    (jet_map_quadratic φ p k D R S J r s x d h hq hD hR hJ hr hom)

#print axioms jet_map_translated_t
#print axioms jet_map_curve_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
