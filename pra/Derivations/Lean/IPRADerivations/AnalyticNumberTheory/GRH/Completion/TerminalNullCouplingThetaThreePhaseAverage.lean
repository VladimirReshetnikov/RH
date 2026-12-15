import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseAverage

/-! # Phase-weighted inversion at three

Supply unshifted integral vector prefactors and natural exponents.
The computed trace average must agree with the original source on
every word in the slice. This identification is a separate hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalConvolutionLinear (integral_inverse_square_power)
open private three_trace_units from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage

variable {M : PRAModel} {x : M.V}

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
  have nil : Uses Ω [] := by simp [Uses]
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  refine three_source_of_live_grid v b d G constant ?_
  intro hd live
  obtain ⟨K,V,T,j,deg,hv,read⟩ := grid hd live
  refine ⟨phasePrefactor s N K V T D,j,deg,?_,?_⟩
  · have ctx := prepend hv (prepend hh (prepend unit nil))
    exact close (maximal M x) ctx (integral_phase_prefactor _ _ _ _ _ _ _
      hp.wk.wk.wk hs.wk.wk.wk cop.wk.wk.wk
      (integral_inverse_square_power _ _ _ hp.wk.wk.wk (item ctx 1) (item ctx 2)) (item ctx 0))
  intro e w
  have ctx := prepend w (prepend (read e w) nil)
  exact close (maximal M x) ctx ((item ctx 1).eqTrans
    (phase_average_word s d L K V T D _ _ e d _ (item ctx 0) (le_refl d)))

#print axioms three_source_of_phase_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
