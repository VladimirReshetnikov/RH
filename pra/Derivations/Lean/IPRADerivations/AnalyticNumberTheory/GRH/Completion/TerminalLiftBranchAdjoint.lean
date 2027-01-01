import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalPolarRoot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaledAdjoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchPrice

/-! # The gain of a branching matrix multiplied by its scalar

Use the reciprocal estimate at the actual output precision. The
denominator may be larger if more boxes are removed. Both an
integral matrix with the given bound and the adjoint of an
isometry are covered. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (squaredGain squaredGain_scaled_ceiling squaredGain_adjoint_ceiling)
open GaussianRationalPolarSample (rootSample root_bound)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (under under_mono)
open SpreadCodedMatrixAlgebra (matId matScale)
open SpreadOrthogonalProjector (adjoint gram)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGramProducer (ratio)
open TerminalLiftCredit (adjusted)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (top bottom)
open TerminalRateClearing (exact_scale)
open TerminalRateJetPrice (diagramClocks)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I M L v : PTm 1)

theorem output_price (Y : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I M L)
    (hy : Γ ⊢[PRAAx] le (divisor s x t I) Y) :
    let p := adjusted s x t B I M L
    let J := scale p.H v
    Γ ⊢[PRAAx] le one J ⋏ under (expense s x t B) Y J (p.output v) := by
  intro p J
  have hp := (exact_scale s x t B srcF srcG (le_trans (le_add_right _ _) large) hB).andE₁
  have hj := scale_positive p.H v hp
  have price := branch_price s x t B I M L J srcF srcG six large hB mesh clocks hj
  refine .andI hj (under_mono (.andI price.andE₁.andE₁ (le_trans price.andE₁.andE₂ hy)) price ?_)
  exact le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ hy)

theorem integral_output (Y H c U m k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I M L)
    (hy : Γ ⊢[PRAAx] le (divisor s x t I) Y)
    (gain : Γ ⊢[PRAAx] squaredGain U m k (ratio (expense s x t B) one)) :
    let p := adjusted s x t B I M L
    let J := scale p.H v
    let z := rootSample one Y (succ H) c
    Γ ⊢[PRAAx] squaredGain (matScale z U m k) m k
      (ratio (top J (p.output v)) (bottom J (p.output v))) := by
  have h := output_price s x t B I M L v Y srcF srcG six large hB mesh clocks hy
  exact squaredGain_scaled_ceiling h.andE₁ h.andE₂ gain
    (root_bound _ _ _ _ h.andE₂.andE₁.andE₂ (Common.one_le_succ H))

theorem adjoint_output (Y H c U m k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I M L)
    (hy : Γ ⊢[PRAAx] le (divisor s x t I) Y)
    (iso : Γ ⊢[PRAAx] gram U m k ≐ matId k) :
    let p := adjusted s x t B I M L
    let J := scale p.H v
    let z := rootSample one Y (succ H) c
    Γ ⊢[PRAAx] squaredGain (matScale z (adjoint U m k) k m) k m
      (ratio (top J (p.output v)) (bottom J (p.output v))) := by
  have h := output_price s x t B I M L v Y srcF srcG six large hB mesh clocks hy
  exact squaredGain_adjoint_ceiling h.andE₁ h.andE₂ iso
    (root_bound _ _ _ _ h.andE₂.andE₁.andE₂ (Common.one_le_succ H))

#print axioms output_price
#print axioms integral_output
#print axioms adjoint_output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
