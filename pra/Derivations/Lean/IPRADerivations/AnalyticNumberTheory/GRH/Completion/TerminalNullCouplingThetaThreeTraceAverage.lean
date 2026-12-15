import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeAverageGrid
import IPRADerivations.Algebra.FiniteSeries.RationalTraceWords

/-! # Take the period-five trace after combining the samples

Each weight now has five coordinates. Only the normalized trace of
their total contribution is compared to the source. The prefactors
and the common grid remain rational. -/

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
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight)
open RationalGaussianEmbedding (scalarZero)
open RationalConvolutionLinear (integralFamily)

variable {M : PRAModel} {x : M.V}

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
  have nil : Uses Ω [] := by simp [Uses]
  have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx] Primes.prime p :=
    prime_num 3 1 (by decide) (by decide) (by decide)
  have hs : ([] : List (Fm PTm 1)) ⊢[PRAAx] le one s :=
    num_le (a := 1) (b := 4) (by decide)
  have cop : ([] : List (Fm PTm 1)) ⊢[PRAAx] neg (dvd p s) :=
    .impI (not_dvd_num 4 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have project (e T u : PTm 1) (g : PTm 2)
      (value : (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω) :
      (y e ≐ unitWeight (RationalFiniteSum.sum (sampleTrace g) T (pairT s u)) N) ∈ Ω :=
    close (maximal M x) (prepend value nil) (Prf.hyp0.eqTrans
      (RationalAlgebra.multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)))
  refine three_source_of_average_grid v b d h r G hh unit ?_ ?_
  · intro hd
    obtain ⟨g,T,u,value,terms⟩ := constant hd
    exact ⟨sampleTrace g,T,pairT s u,project _ _ _ _ value,
      close (maximal M x) (prepend terms nil)
        (integral_sample_traces g _ _ _ _ hp.wk hs.wk cop.wk .hyp0)⟩
  intro hd live
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid hd live
  refine ⟨f,sampleTrace g,traceWeights W T s,A,T,j,deg,?_,ha,?_⟩
  · exact close (maximal M x) (prepend hw nil) (integral_trace_weights _ _ _ _ hp.wk hs.wk cop.wk .hyp0)
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  exact ⟨pairT s u,project _ _ _ _ value,close (maximal M x) (prepend terms nil)
    (trace_word_terms f g _ _ _ _ _ _ _ _ _ _ _ _ .hyp0)⟩

#print axioms three_source_of_trace_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
