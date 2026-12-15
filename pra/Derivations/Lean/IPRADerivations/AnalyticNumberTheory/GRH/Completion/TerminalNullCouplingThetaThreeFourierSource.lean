import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage
import IPRADerivations.Algebra.FiniteSeries.RationalCyclotomicFourier

/-! # A period-five Fourier test for the rational source at three

The source must be the trace of one fixed input channel. It suffices
to identify the five Fourier transforms of the channels with word
coefficients from integral prefactors shared across the whole slice.
A common offset in the five coordinates is allowed independently at
each frequency and each word. The inverse phases and normalization
are computed internally. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open private three_trace_units from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTraceAverage

variable {M : PRAModel} {x : M.V}

theorem three_source_of_fourier_reads (v : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let N := Algebra.FiniteSeries.wordBlock d L
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    let s : PTm 1 := num 4
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (F : PTm 2) (a V j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ lt a (succ s) ∈ Ω ∧ integralMatrices p V (succ s) N (succ s) ∈ Ω ∧
        ∀ e, word e →
          let Y := inst2 F e (var 0)
          (y e ≐ rationalTrace (entry Y a) s) ∈ Ω ∧
          cyclotomicReads (succ s) N V Y
            (readParams d L (threeGridTable v b d) (num 5) e d (pw (num 28) j)) ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L N word y s constant grid
  have nil : Uses Ω [] := by simp [Uses]
  obtain ⟨hp,hs,cop⟩ := three_trace_units
  have period : ([] : List (Fm PTm 1)) ⊢[PRAAx] Primes.prime (succ s) :=
    prime_num 5 2 (by decide) (by decide) (by decide)
  have unit : ([] : List (Fm PTm 1)) ⊢[PRAAx] neg (dvd p (succ s)) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  refine three_source_of_live_grid v b d G constant ?_
  intro hd live
  obtain ⟨F,a,V,j,deg,ha,hv,read⟩ := grid hd live
  refine ⟨fourierPrefactor s N a V,j,deg,?_,?_⟩
  · exact close (maximal M x) (prepend hv nil)
      (integral_fourier_prefactor _ _ _ _ _ hp.wk hs.wk cop.wk unit.wk .hyp0)
  intro e w
  obtain ⟨value,terms⟩ := read e w
  have ctx := prepend value (prepend terms (prepend w (prepend ha nil)))
  exact close (maximal M x) ctx ((item ctx 0).eqTrans
    (cyclotomic_prefactor_read s d L a V _ _ e d _ _ period.wk.wk.wk.wk
      (item ctx 3) (item ctx 2) (le_refl d) (item ctx 1)))

#print axioms three_source_of_fourier_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
