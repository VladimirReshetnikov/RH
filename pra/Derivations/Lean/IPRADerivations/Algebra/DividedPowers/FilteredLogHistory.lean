import IPRADerivations.Algebra.DividedPowers.ProjectedLogHistory
import IPRADerivations.Algebra.FiniteSeries.TruncatedAction

/-! # The projected logarithm at all positive truncation orders

Use the original horizontal derivative at p−1 as scalar. When that
index is absent, the power with exponent p+1 already vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem filtered_log_history (p d D R S X U a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (eq : Γ ⊢[PRAAx] filteredParameterEquation p d D (inertDegree p) R S a X) :
    let q := pw p (d+d)
    let r := residueRelation q p D R
    let Y := dividedParameter q p D d
      (shiftRescale q D R S (succ d) X (curveParameter p (d+d) D (inertDegree p) R S d a))
    let L := linearFrobeniusSeries p D r zero d (coeffUnit p D r zero) two
    let H := curveHistory q D R S a (coeffZero q D) d
    let C := coeffScale p D one (inst2 readX (pred p) H)
    Γ ⊢[PRAAx] projectJet p D (succ d) (projectedLogSeries p d D R S U Y a E) ≐
      jetAct p D r zero (succ d) C (jetPower p D r zero (succ d) L (succ p)) := by
  intro q r Y L H C
  refine (filtered_log_projection p d D R S X U a E hp hd hD hR eq).eqTrans ?_
  ipra_cases (lt_or_le (pred p) (succ d)) as [live,short] with [hp,hd,hD,hR,he,change]
  · exact jet_act_congr _ _ _ _ _ (projected_log_history p d D D R S U a E
      hp hd hD hR (le_refl _) live he change) (.eqRefl _)
  · have hr := residue_relation_lt q p D R (le_trans Common.one_le_two hp.andE₁)
    have vanish := (linear_frobenius_series p D r zero d (coeffUnit p D r zero) two
      hp hD hr Common.one_le_two).andE₁
    have lt := Common.pred_lt (Common.pos_of_two_le hp.andE₁)
    exact jet_act_power_truncated _ _ _ _ _ _ _ _ _ vanish
      (le_trans short (le_trans (le_of_lt lt) (le_succ_self p)))

#print axioms filtered_log_history

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
