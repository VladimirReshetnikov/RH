import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointObservation

/-! Identify the actual first-column Hankel reading with the trace
of the two powers in the shared model. This needs only the original
short generator trace and one intertwining identity. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeKrylov (sample subst_sample paired pairing rows subst_rows dual subst_dual row_at
  col col_at col_orbit col_product columns orbit orbit_zero subst_orbit)
open TerminalLatticePolynomial (power mapped exactTraces)
open TerminalLatticeBlocks (vector repeatMatrix seed diagonalRow slice_same)
open TerminalIndexedMatrix (lift)
open TerminalLatticeMixed (exactMoment)
open RationalGaussianEmbedding (embed)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_mixed (A W X s T m i j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m) :
    Γ ⊢[PRAAx] embed (exactMoment T (TerminalLatticeMixed.orbit X m j) m i) ≐ mixed A W s i j := by
  let Z := lift (TerminalLatticeMixed.orbit X m j) m
  have hm := le_trans (Common.one_le_succ _) hi
  have a := chain (post Z m (factor_hankel _ _ _ _ hs t)) (assoc _ _ _ _ _ _ _)
  have b := chain (slice_same a hm) (col_product _ _ _ _ _ _ hm)
  refine (exact_entry _ _ _ _ hi).eqTrans ((col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans ?_)
  exact (read b hi (le_refl one)).eqTrans ((at_row _ _ _ _ _ _ hi).eqTrans
    (read_mixed _ _ _ _ _ _ hs (first_column _ _ _ _ _ _ hs hm h)))

#print axioms exact_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
