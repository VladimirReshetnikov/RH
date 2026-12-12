import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialSplit
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail

/-! Pass from an arbitrarily long auxiliary Taylor table to the short
first disk. Horner contraction controls the entire discarded prefix by
twice the common coefficient bound. The outer radius then contributes
a factor of R for every retained coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AnchorGermTruncation (truncatedTable wide_circle)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FootJoinAgreement (inner_symm inner_congr inner_trans)
open FootJoinTruncation (truncated_buffer)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianContractiveHornerTail (prefix_bound)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianFiniteLogarithmCompositionTail (tail_identity)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation expansion_entries)
open GaussianRationalPowerExpansion (partialSum)
open GaussianRationalReciprocal (bounded_product bounded_power bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderCauchyScaledCircle (normalized_coefficient_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCoefficientBuffer (buffer_length)
open RHContourInitialSplit (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tail (P D d A R w : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (hR : Γ ⊢[PRAAx] le two R) (cap : Γ ⊢[PRAAx] diskCap P R one A one)
    (hw : Γ ⊢[PRAAx] bounded w one R) :
    let z := qmul (radiusPoint R one) w
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate (truncatedTable P D d) z)
      (A*two) (pw R (succ d)) := by
  intro z
  let t := radiusPoint R one
  let Q := dilated P D t
  let j := monus D d
  have hQ := dilated_length (Γ := Γ) P D t
  have hj : Γ ⊢[PRAAx] le j (length Q) :=
    le_trans (Common.monus_le_self D d) (le_congr (.eqRefl _) hQ.eqSymm (le_succ_self D))
  have h := le_trans Common.one_le_two hR
  have half := bounded_radius_mono _ _ _ one two h Common.one_le_two (by ipra_le! with [hR]) hw
  have coeff := normalized_coefficient_bounds P D t A hP (wide_circle P R A one cap)
  have hp := bounded_power w one R (succ d) h hw
  have prod := bounded_product _ _ _ _ _ _ (le_refl one)
    (GaussianFactorBudget.power_positive _ _ h) (prefix_bound Q w A one j coeff half hj) hp
  have rest : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (partialSum Q D w (succ d))
      (A*two) (pw R (succ d)) :=
    bound_congr (tail_identity Q D d w hQ hd).eqSymm
      ((congrMul (.eqRefl _) (GaussianPolynomialPerturbation.one_power _)).eqTrans
        (Common.mul_one_right _)) (one_mul _) prod
  have low : Γ ⊢[PRAAx] partialSum Q D w (succ d) ≐ partialSum P D z (succ d) :=
    GaussianRationalSumSegments.prefix_entries_congr _ _ (succ D) (succ d)
      (expansion_entries P D t w)
      (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm (add_le_add_right one hd))
  exact distance_congr (dilation_evaluation P D t w hP)
    (low.eqTrans (GaussianPolynomialLowPrefix.original_evaluation P D d z hd).eqSymm)
    (.eqRefl _) (.eqRefl _) rest

private theorem at_point (P D d A R e u : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (hR : Γ ⊢[PRAAx] le two R) (cap : Γ ⊢[PRAAx] diskCap P R one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit e) (pw R (succ d))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let z := qmul (radiusPoint one (num 8)) u
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate (truncatedTable P D d) z) one (unit e) := by
  intro z
  let w := qmul (radiusPoint one R) z
  have h := le_trans Common.one_le_two hR
  have hz : Γ ⊢[PRAAx] bounded z one one := by
    unfold z
    ipra_bound_arith with [radius_bounded (Γ := Γ) one (num 8) (by ipra_pos)]
  have hw : Γ ⊢[PRAAx] bounded w one R := by
    unfold w
    ipra_bound_arith with [radius_bounded one _ h]
  have eq : Γ ⊢[PRAAx] qmul (radiusPoint R one) w ≐ z := by
    ipra_gauss_eq with [h] using [w,z,radiusPoint,radiusNumerator]
  have close := tail P D d A R w hP hd hR cap hw
  exact distance_congr (evaluate_congr (.eqRefl _) eq) (evaluate_congr (.eqRefl _) eq)
    (.eqRefl _) (.eqRefl _) (distance_radius_mono _ _ _ _ one (unit e)
      (GaussianFactorBudget.power_positive _ _ h) (unit_positive e)
      (le_congr (.eqRefl _) (one_mul _).eqSymm paid) close)

theorem reduce (g : Grid) (μ : PTm 2) (D d N x A R e : PTm n)
    (hd : Γ ⊢[PRAAx] le d D) (hR : Γ ⊢[PRAAx] le two R)
    (cap : Γ ⊢[PRAAx] diskCap (table g μ D N x) R one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit e) (pw R (succ d))) :
    Γ ⊢[PRAAx] innerAgreement (table g μ d N x) (table g μ D N x) e := by
  refine inner_symm _ _ _ (inner_congr _ _ _ _ _ _ (.eqRefl _)
    (truncated_buffer _ _ D d N _ hd) (.eqRefl _) ?_)
  unfold innerAgreement
  ipra_enter [hu] with [hd,hR,cap,paid]
  exact at_point _ _ _ _ _ _ (var 0) (buffer_length _ _ _ _ _) hd hR cap paid hu

#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTruncation
