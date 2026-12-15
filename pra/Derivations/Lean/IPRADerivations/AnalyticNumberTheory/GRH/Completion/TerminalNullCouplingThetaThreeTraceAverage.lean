import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeAverageGrid
import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceTrace

/-! # Take the period-five trace after combining the samples

Compare only the trace of the total contribution to the source.
Allow either one vector weight per sample or an independent integral
prefactor for each of its five coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le not_dvd_num)
open TerminalModelGuard (theory maximal)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalConvolutionLinear (integralFamily)

variable {M : PRAModel} {x : M.V}

private theorem three_trace_units :
    let Γ : List (Fm PTm 1) := []
    let p : PTm 1 := num 3
    let s : PTm 1 := num 4
    (Γ ⊢[PRAAx] Primes.prime p) ∧ (Γ ⊢[PRAAx] le one s) ∧ (Γ ⊢[PRAAx] neg (dvd p s)) :=
  ⟨prime_num 3 1 (by decide) (by decide) (by decide),
    num_le (a := 1) (b := 4) (by decide),
    .impI (not_dvd_num 4 3 (by decide) (by decide) (.eqRefl _) .hyp0)⟩

theorem three_source_of_trace_samples (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm 1),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          ∃ u : PTm 1,
          (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
          wordPowerTerms f (sampleTrace g) d L W A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) (pairT s u) ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y s N hh unit constant grid
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have source := word_slice_of_trace_samples (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r s y hp hs cop hh unit constant grid
  exact three_source_of_live_grid v b d G source.1 source.2

theorem three_source_of_trace_average (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm 1),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ integralRows p W T (succ s) ∈ Ω ∧
        integralFamily f p A T (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          ∃ u : PTm 1,
          (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
          vectorWordTerms f g d L W A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) u s ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y s N hh unit constant grid
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have source := word_slice_of_trace_average (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r s y hp hs cop hh unit constant grid
  exact three_source_of_live_grid v b d G source.1 source.2

theorem three_source_of_matrix_average (v : FamilyNetwork 1) (b d h r : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm 1),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (g : PTm 2) (A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧
        integralMatrices p A T (succ s) (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          ∃ u : PTm 1,
          (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
          matrixWordTerms g s d L A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) u ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y s N hh unit constant grid
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have source := word_slice_of_matrix_average (maximal M x) p d L (threeGridTable v b d)
    (num 5) (num 4) (num 28) h r s y hp hs cop hh unit constant grid
  exact three_source_of_live_grid v b d G source.1 source.2

#print axioms three_source_of_trace_samples
#print axioms three_source_of_matrix_average
#print axioms three_source_of_trace_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
