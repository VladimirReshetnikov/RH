import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeRationalSource
import IPRADerivations.Algebra.FiniteSeries.RationalWordLinear

/-! # A weighted family of rational products at three

The weights and prefactors are chosen once per degree. Each term of
the given sum may use its own prefactor but the fifth power and the
denominator are shared. The family length is internal to the model. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalConvolutionLinear (integralFamily weightedTable weighted_table_integral)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_weighted_grid (v : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm 1),
        (d ≐ num 4*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          let u := pairT e (var 0)
          (y e ≐ RationalFiniteSum.sum g T u) ∈ Ω ∧
          wordPowerTerms f g d L W A T (threeGridTable v b d) (num 5) e d (pw (num 28) j) u ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y constant grid
  refine three_source_of_live_grid v b d G constant ?_
  intro hd live
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid hd live
  have nil : Uses Ω [] := by simp [Uses]
  have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx] Primes.prime p :=
    prime_num 3 1 (by decide) (by decide) (by decide)
  have rows := prepend hw (prepend ha nil)
  refine ⟨weightedTable f W A T (Algebra.FiniteSeries.wordBlock d L),j,deg,?_,?_⟩
  · exact close (maximal M x) rows (weighted_table_integral f _ _ _ _ _ hp.wk.wk (item rows 0) (item rows 1))
  intro e w
  obtain ⟨value,terms⟩ := read e w
  have ctx := prepend w (prepend value (prepend terms nil))
  exact close (maximal M x) ctx ((item ctx 1).eqTrans
    (weighted_word_sum f g d L W A T _ _ e d _ _ (item ctx 0) (le_refl d) (item ctx 2)))

#print axioms three_source_of_weighted_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
