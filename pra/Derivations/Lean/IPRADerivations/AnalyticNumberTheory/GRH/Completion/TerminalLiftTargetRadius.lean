import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianScaledBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetShort

/-! # Scaled generator columns on the last diagram

The marked projection may scale a column by as much as the square of
the group size. The entry bound for the whole image still fits the
radius used in the short-column allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianColumnEnergy (auxiliaryRadius subst_auxiliaryRadius)
open GaussianRootScheduleOrder (unit_mul_bound)
open GaussianScaledColumn (blocks stacked_radius)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadColumnBasis (width coefficients)
open TerminalDeterminantProduct (directRoom radiusCap)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGeneratorFilling (filled subst_filled)
open TerminalReferenceGram (count selected)

variable {M : PRAModel} {z : M.V} (s : Inputs) (t B : PTm 1)

def generatorBlocks (M : PRAModel) (z : M.V) (X c k r G : PTm 1) :=
  let D := pairedTarget s cutoffCoordinate t
  let d := slots s cutoffCoordinate t
  blocks M z X (coefficients D d) c (count D d) k (width D d) r (G*G)

theorem target_radius {X c k r G : PTm 1} (gen : Generated M z)
    (hb : le one (targetWidth s cutoffCoordinate t) ∈ theory M z)
    (hg : le G (pw two (directRoom s t B)) ∈ theory M z)
    (room : let q := targetDimension s cutoffCoordinate t
      le (q*q*slots s cutoffCoordinate t) (directRoom s t B) ∈ theory M z)
    (cols : generatorBlocks s t M z X c k r G) :
    let D := pairedTarget s cutoffCoordinate t
    let d := slots s cutoffCoordinate t
    let b := targetWidth s cutoffCoordinate t
    auxiliaryRadius (filled (selected D d) X c b (count D d) k) (b*c) k r (radiusCap s t B) ∈ theory M z := by
  intro D d b
  let m := retainedFillingCount D d
  let R := directRoom s t B
  have hm : le one m ∈ theory M z := by
    ipra_derive [hb]
    exact le_congr (.eqRefl _) (paired_target_count s cutoffCoordinate t).eqSymm hb
  have cap : le (G*G*pw two R) (radiusCap s t B) ∈ theory M z := by
    ipra_derive [hg]
    have h := unit_mul_bound (unit_mul_bound hg hg) (le_refl (pw two R))
    exact le_trans h (pw_le_pw_exp Common.one_le_two
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right R (show _ ⊢[PRAAx] le (num 3) (num 5) by ipra_le!))))
  have bound := stacked_radius (A := matrix (selected D d) m (count D d)) gen hm cap
    (fun i p hi hp => by
      ipra_derive [hi,hp,room]
      exact target_expanded_bound s cutoffCoordinate t room i p hi hp) cols
  ipra_derive [bound]
  unfold b
  ipra_rw [← paired_target_count s cutoffCoordinate t] using [subst_filled,subst_auxiliaryRadius]
  exact bound

#print axioms target_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
