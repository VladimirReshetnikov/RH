import IPRADerivations.Algebra.DividedPowers.FilteredParameter
import IPRADerivations.Algebra.DividedPowers.ProjectedLogSecond
import IPRADerivations.Algebra.FiniteSeries.LogParameterReduction
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # The filtered logarithm in the full residue algebra

Keep the reduced relation of the coefficient ring. Its width D
is independent of the period p²−1 used for the differential. -/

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
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_square subst_inertDegree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open CoordinateCoefficients PackedMonicCoefficients

def projectedLogCoefficient (p d D R S U a E : PTm n) :=
  let q := pw p (d+d)
  let I := inertDegree p
  let χ := projectedChi q p D I R S d a E
  let ω := omegaDigits p D I d (projectedOmega q D I R S d a E)
  logOuter p (d+d) D R S U zero zero (entry χ (pred p)) (entry ω zero)
omit [Coefficients] in
ipra_subst projectedLogCoefficient [subst_inertDegree,subst_logOuter,subst_projectedChi,
  subst_omegaDigits,subst_projectedOmega,pw,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem filtered_log_projection (p d D R S X U a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (eq : Γ ⊢[PRAAx] filteredParameterEquation p d D (inertDegree p) R S a X) :
    let q := pw p (d+d)
    let r := residueRelation q p D R
    let Y := dividedParameter q p D d
      (shiftRescale q D R S (succ d) X (curveParameter p (d+d) D (inertDegree p) R S d a))
    let L := linearFrobeniusSeries p D r zero d (coeffUnit p D r zero) two
    let C := coeffScale p D one (projectedLogCoefficient p d D R S U a E)
    Γ ⊢[PRAAx] projectJet p D (succ d) (projectedLogSeries p d D R S U Y a E) ≐
      jetAct p D r zero (succ d) C (jetPower p D r zero (succ d) L (succ p)) := by
  intro q r Y L C
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hr := residue_relation_lt q p D R (le_trans Common.one_le_two hp.andE₁)
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power _ _ hp.andE₁ hk) hD hR
  have period := (inert_square p hp).eqTrans (Common.pw_two p).eqSymm
  have row := eq.andE₂.andE₂
  ipra_rw [period] at row using [subst_jetAdd,subst_jetPower,subst_jetScale,subst_fullKernelJet]
  unfold C
  rw [coordinate_scale]
  exact project_log_frobenius p (d+d) D D R S r zero U d two Y _ _ _ hp hD hr hom
    Common.one_le_two eq.andE₂.andE₁ row

#print axioms subst_projectedLogCoefficient
#print axioms filtered_log_projection

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
