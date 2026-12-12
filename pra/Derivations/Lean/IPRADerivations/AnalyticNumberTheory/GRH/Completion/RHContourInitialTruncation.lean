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
open GaussianRationalHorner (evaluate qmul qzero qadd horner horner_zero horner_succ)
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

private theorem tail (P D d A R q w : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (hq : Γ ⊢[PRAAx] le two q) (cap : Γ ⊢[PRAAx] diskCap P R one A one)
    (hw : Γ ⊢[PRAAx] bounded w one q) :
    let z := qmul (radiusPoint R one) w
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate (truncatedTable P D d) z)
      (A*two) (pw q (succ d)) := by
  intro z
  let t := radiusPoint R one
  let Q := dilated P D t
  let j := monus D d
  have hQ := dilated_length (Γ := Γ) P D t
  have hj : Γ ⊢[PRAAx] le j (length Q) :=
    le_trans (Common.monus_le_self D d) (le_congr (.eqRefl _) hQ.eqSymm (le_succ_self D))
  have h := le_trans Common.one_le_two hq
  have half := bounded_radius_mono _ _ _ one two h Common.one_le_two (by ipra_le! with [hq]) hw
  have coeff := normalized_coefficient_bounds P D t A hP (wide_circle P R A one cap)
  have hp := bounded_power w one q (succ d) h hw
  have prod := bounded_product _ _ _ _ _ _ (le_refl one)
    (GaussianFactorBudget.power_positive _ _ h) (prefix_bound Q w A one j coeff half hj) hp
  have rest : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (partialSum Q D w (succ d))
      (A*two) (pw q (succ d)) :=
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

/-- Horner evaluation depends only on the normalized argument. -/
theorem evaluation (P x y : PTm n)
    (eq : Γ ⊢[PRAAx] qadd qzero x ≐ qadd qzero y) :
    Γ ⊢[PRAAx] evaluate P x ≐ evaluate P y := by
  suffices ∀ k, Γ ⊢[PRAAx] horner P x k ≐ horner P y k from this _
  intro k
  ipra_induct k
  · exact (horner_zero _ _).eqTrans (horner_zero _ _).eqSymm
  · ipra_step [ih] with [eq]
    refine (horner_succ _ _ _).eqTrans (Prf.eqTrans ?_ (horner_succ _ _ _).eqSymm)
    ipra_rw [ih]
    ipra_gauss_eq with [eq]

/-- A bound uniform in the discarded degree. The ratio between the
outer and inner radii gives one factor of q per retained power. -/
theorem geometric (P D d A R q r z : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (hR : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le two q)
    (room : Γ ⊢[PRAAx] le (q*r) R) (cap : Γ ⊢[PRAAx] diskCap P R one A one)
    (hz : Γ ⊢[PRAAx] bounded z r one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate (truncatedTable P D d) z)
      (A*two) (pw q (succ d)) := by
  let w := qmul (radiusPoint one R) z
  have h := le_trans Common.one_le_two hq
  have hw : Γ ⊢[PRAAx] bounded w one q := by
    unfold w
    ipra_bound_arith with [radius_bounded one _ hR,room]
  have eq : Γ ⊢[PRAAx] qadd qzero (qmul (radiusPoint R one) w) ≐ qadd qzero z := by
    ipra_gauss_eq with [hR] using [w,radiusPoint,radiusNumerator]
  exact distance_congr (evaluation _ _ _ eq) (evaluation _ _ _ eq)
    (.eqRefl _) (.eqRefl _) (tail P D d A R q w hP hd hq cap hw)

theorem close (P D d A R e z : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (hR : Γ ⊢[PRAAx] le two R) (cap : Γ ⊢[PRAAx] diskCap P R one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit e) (pw R (succ d)))
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate (truncatedTable P D d) z) one (unit e) := by
  have h := le_trans Common.one_le_two hR
  exact distance_radius_mono _ _ _ _ one (unit e) (GaussianFactorBudget.power_positive _ _ h)
    (unit_positive e) (le_congr (.eqRefl _) (one_mul _).eqSymm paid)
    (geometric P D d A R R one z hP hd h hR (by ipra_le!) cap hz)

theorem reduce (g : Grid) (μ : PTm 2) (D d N x A R e : PTm n)
    (hd : Γ ⊢[PRAAx] le d D) (hR : Γ ⊢[PRAAx] le two R)
    (cap : Γ ⊢[PRAAx] diskCap (table g μ D N x) R one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit e) (pw R (succ d))) :
    Γ ⊢[PRAAx] innerAgreement (table g μ d N x) (table g μ D N x) e := by
  refine inner_symm _ _ _ (inner_congr _ _ _ _ _ _ (.eqRefl _)
    (truncated_buffer _ _ D d N _ hd) (.eqRefl _) ?_)
  unfold innerAgreement
  ipra_enter [hu] with [hd,hR,cap,paid]
  ipra_scope u sh Δ shifting [A]
  refine close _ _ _ _ _ _ _ (buffer_length _ _ _ _ _) hd hR cap paid ?_
  ipra_bound_arith with [radius_bounded (Γ := Δ) one (num 8) (by ipra_pos)]

#print axioms geometric
#print axioms close
#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTruncation
