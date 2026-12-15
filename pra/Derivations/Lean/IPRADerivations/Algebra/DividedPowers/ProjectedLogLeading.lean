import IPRADerivations.Algebra.DividedPowers.ProjectedLeading
import IPRADerivations.Algebra.FiniteSeries.LogWeightLeading
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # The projected leading logarithmic coefficient

The modified inverse velocity retains constant coefficient one.
Clearing the leading denominator in the source modulus before
projection identifies the inert coefficient as minus the row of X
at degree p−1. No condition on the exceptional digit is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_log_leading_at (p h D I J R S U d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) D))
    (hI : Γ ⊢[PRAAx] le one I) (hJ : Γ ⊢[PRAAx] le J D)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) E two)
    (gap : Γ ⊢[PRAAx] lt (pred p) I) (live : Γ ⊢[PRAAx] lt (pred p) (succ d)) :
    let q := pw p h
    let χ := projectedChi q p D I R S d a E
    let ω := omegaDigits p D I d (projectedOmega q D I R S d a E)
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] coeffScale p J one C ≐
      coeffScale p J (pred p) (entry (projectedX q D R S d a E) (pred p)) := by
  let q := pw p h
  let X := projectedX q D R S d a E
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have hdiv := base_divides_power p h hp.andE₁ hh
  have pos := le_trans Common.one_le_two hp.andE₁
  have big := le_trans Common.one_le_two hq
  have fixed : Γ ⊢[PRAAx] jetAct q D R S (succ d) (coeffUnit q D R S) X ≐ X :=
    eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR
  have row := (jet_act_at q D R S (succ d) (coeffUnit q D R S) X (pred p) live).eqSymm.eqTrans
    (entry_congr fixed (.eqRefl _))
  have chi := projected_chi_leading q p D I R S d a E hq hD hR hd he gap live
  have init := projected_omega_initial q D I R S d a E hq hD hR hd he
  have omega := (omega_digits_initial p D I d _ hI hd).eqTrans init
  have source := log_outer_leading p h D R S U _ _ _ hp hh hD hR row chi omega
  refine coeff_projected_sign _ _ _ _ _ pos big hdiv ?_
  have map (m A : PTm n) :
      Γ ⊢[PRAAx] coeffScale p J one (coeffScale q D m A) ≐
        coeffScale p J m (coeffScale p J one A) := by
    simp only [coordinate_scale]
    exact FiniteAlgebra.project_scale _ _ _ _ _ _ pos big hdiv hJ
  exact (map _ _).eqSymm.eqTrans ((scalar_right_congr _ _ _ source).eqTrans (map _ _))

#print axioms projected_log_leading_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
