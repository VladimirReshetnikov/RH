import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealReportTerminal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.Foundations.MonusBounds

/-! The final exponent lies below one by at least 1/(2E).
At this endpoint the unregularized reciprocal is therefore uniformly
bounded, independently of the mesh refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTerminalGap

open_ipra
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qsub_congr)
open JoinNoGoOrder (lower_radius lower_mono)
open ReferenceModelAlgebra (lower_negative)
open RHContourRealCentre (denominator point lastIndex index_split)
open RHContourRealPath (steps scale_positive)
open RHContourRealPoleClearance (physical)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

open private positive_radius_difference from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem terminal (J W C E D F : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] lt C E) (wide : Γ ⊢[PRAAx] le (two*E) F) :
    let z := point J W E D (steps W C E D)
    Γ ⊢[PRAAx] lower (qsub z (chartOne (chartOrigin J))) one F := by
  intro z
  let r := chartOrigin J
  let V := denominator W E D
  let a := lastIndex W C D
  let gap := monus (one*V) (a*one)
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ Common.one_le_two (scale_positive W E D hW hE hD)
  have h2 := Common.one_le_mul _ _ Common.one_le_two hE
  have ha : Γ ⊢[PRAAx] qsub z r ≐ radiusPoint a V := by
    have read := physical J W E D (steps W C E D) hW hE hD
    ipra_rw [index_split W C E D hE (le_of_lt hC),add_monus'] at read
    exact read
  have room : Γ ⊢[PRAAx] le (a*one+W*D) (one*V) := by
    ipra_le! with [mul_le_mul_right (W*D) (show Γ ⊢[PRAAx] le (succ C) E from hC)]
      using [a,V,lastIndex,denominator,RHContourRealPath.scale]
  have order := le_trans (le_add_right _ _) room
  have low : Γ ⊢[PRAAx] le (W*D) gap := le_monus_of_add_le
    (by ipra_le! with [room])
  have rhs : Γ ⊢[PRAAx] qsub qone (qsub z r) ≐ radiusPoint gap (one*V) :=
    (qsub_congr (.eqRefl qone) ha).eqTrans (positive_radius_difference one one a V
      (le_refl _) hV order)
  have eq : Γ ⊢[PRAAx] qsub z (chartOne r) ≐ qnegative (qsub qone (qsub z r)) := by
    ipra_gauss_eq using [chartOne]
  have bound := lower_radius gap (one*V) one (two*E) (Common.one_le_mul _ _ (le_refl _) hV) h2
    (by ipra_le! with [mul_le_mul_left (two*E) low] using [V,denominator,RHContourRealPath.scale])
  exact lower_mono _ one _ one F h2 (le_trans h2 wide)
    (lower_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (lower_negative _ _ _
      (lower_congr rhs.eqSymm (.eqRefl _) (.eqRefl _) bound))) (mul_le_mul_left one wide)

#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTerminalGap
