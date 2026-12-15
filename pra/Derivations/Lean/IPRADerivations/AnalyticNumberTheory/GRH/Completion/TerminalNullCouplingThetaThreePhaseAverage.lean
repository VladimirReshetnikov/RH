import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage
import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceFourier

/-! # Vector-weighted inversion at three

An integral vector at each sample may carry both a scalar value and
a phase. The source identification remains a hypothesis on each word.
Ordinary phase averages follow by using basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open private three_trace_units from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage

variable {M : PRAModel} {x : M.V}

theorem three_source_of_vector_average (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let N := Algebra.FiniteSeries.wordBlock d L
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    let D := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ X V T j : PTm 1, (d ≐ num 4*j) ∈ Ω ∧
        integralRows p X T (succ s) ∈ Ω ∧ integralMatrices p V T N (succ s) ∈ Ω ∧
        ∀ e, word e →
          (y e ≐ vectorAverage s N X V T D
            (readParams d L (threeGridTable v b d) (num 5) e d (pw (num 28) j))) ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L N word y s D hh unit constant grid
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have source := word_slice_of_vector_average (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r s y hp hs cop hh unit constant grid
  exact three_source_of_live_grid v b d G source.1 source.2

theorem three_source_of_phase_average (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let N := Algebra.FiniteSeries.wordBlock d L
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    let D := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ K V T j : PTm 1, (d ≐ num 4*j) ∈ Ω ∧ integralMatrices p V T N (succ s) ∈ Ω ∧
        ∀ e, word e →
          (y e ≐ phaseAverage s N K V T D
            (readParams d L (threeGridTable v b d) (num 5) e d (pw (num 28) j))) ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L N word y s D hh unit constant grid
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have source := word_slice_of_phase_average (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r s y hp hs cop hh unit constant grid
  exact three_source_of_live_grid v b d G source.1 source.2

#print axioms three_source_of_vector_average
#print axioms three_source_of_phase_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
