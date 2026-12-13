import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksAnnihilator

/-! The fine survey proves integrality of the shared monic
coefficients at every prime. Read its extended trace table only
in the proof of the first lattice extension. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticePolynomial (annihilator)
open TerminalTraceRecovery (modulus)
open TerminalIndexedMatrix (lift)
open TerminalCrossScalar (rows)
open TerminalLatticeChart (checkedSurvey survey_rank surveyed modulus_of_traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem surveyed_generator (p A F s B T H Q D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] annihilator (rows F s) (lift A s) s s)
    (e : Γ ⊢[PRAAx] F ≐ modulus T s)
    (v : Γ ⊢[PRAAx] checkedSurvey B T s H Q D) :
    Γ ⊢[PRAAx] satisfiesMonic p A s := by
  refine generator_monic _ _ _ _ hp hs h ?_
  ipra_rw [e] using [TerminalWeightedLocal.subst_coefficients]
  have t := survey_rank _ _ _ _ _ _ v
  exact modulus_of_traces _ _ _ hp hs t (surveyed _ _ _ _ _ _ _ hp t v)

#print axioms surveyed_generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
