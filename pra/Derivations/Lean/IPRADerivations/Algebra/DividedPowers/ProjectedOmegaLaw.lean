import IPRADerivations.Algebra.DividedPowers.ProjectedVelocityResidue
import IPRADerivations.Algebra.DividedPowers.ProjectedDifferentials
import IPRADerivations.Algebra.FiniteSeries.OmegaDigits
import IPRADerivations.Algebra.FiniteSeries.InverseDigit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # The logarithmic differential at full coefficient width

The exceptional inverse coefficient only matters once the truncation
reaches p². At that point the input test forces its residue to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open LeanProofs.IPRA.Algebra.FiniteSeries
open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_multiply scalar_residue_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open Coefficients CoordinateCoefficients

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_square inert_degree)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}


theorem projected_omega_residue (p d D R S a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hm : Γ ⊢[PRAAx] le (p*p) d)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    let q := pw p (d+d)
    let I := inertDegree p
    Γ ⊢[PRAAx] scalarVector p D one (entry (projectedOmega q D I R S d a E) I) ≐
      digitRows p D zero := by
  let k := d+d
  let q := pw p k
  let I := inertDegree p
  have hI := le_trans Common.one_le_two (inert_degree p hp.andE₁)
  have hi : Γ ⊢[PRAAx] lt I d := le_congr (inert_square p hp).eqSymm (.eqRefl _) hm
  have hd := le_trans hI (le_of_lt hi)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have pos := le_trans Common.one_le_two hq
  have hB := projected_velocity_initial q D I R S d a E hq hD hR hd he
  have hW := projected_omega_initial q D I R S d a E hq hD hR hd he
  have inv := projected_omega_mul q D I R S d a E hq hD hR hd he
  have z := projected_velocity_residue p d D R S a C E hp hD hR hm he change test
  exact inverse_digit_residue q p D R S (succ d) I _ _ (le_trans Common.one_le_two hp.andE₁)
    hq (base_divides_power _ _ hp.andE₁ (le_trans hd (le_add_right d d))) hD hR hI (Common.lt_succ_of_le (le_of_lt hi))
    (congruence_part_support _ _ _ _ _ _) hB hW inv z

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [UnitReduction] in
theorem inert_period_value (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inertDegree p ≐ pred (pw p two) :=
  (pred_succ _).eqSymm.eqTrans (congrPred ((inert_square p hp).eqTrans (Common.pw_two p).eqSymm))

theorem projected_omega_law (p d D R S a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    let q := pw p (d+d)
    let I := inertDegree p
    let W := projectedOmega q D I R S d a E
    Γ ⊢[PRAAx] logDifferentialLaw p (d+d) D d W (omegaDigits p D I d W) := by
  refine omega_digits_law _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two (inert_degree p hp.andE₁)) (inert_period_value p hp) (.impI ?_)
  exact projected_omega_residue p d D R S a C E hp.wk hD.wk hR.wk
    (le_congr (inert_square p hp.wk) (.eqRefl _) Prf.hyp0) he.wk change.wk test.wk

#print axioms projected_omega_residue
#print axioms inert_period_value
#print axioms projected_omega_law

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
