import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointVector

/-! Read an arbitrary propagated first column against a row of
the orbit table. In the repeated model that column consists of all
the entries of the second matrix power. -/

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

theorem at_row (U a b r m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rightMap (rows U a r m) b m r one) i zero ≐ sample U a b r i := by
  have t := pairing (Γ := Γ) U a b r i zero
  unfold paired at t
  ipra_rw [orbit_zero,add_zero] at t using [subst_cell,subst_rightMap,subst_sample]
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    (Prf.eqTrans ?_ ((right_map_cell _ _ _ _ _ _ _ (le_refl one) (le_refl one)).eqSymm.eqTrans t))
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hk] with [hi] using [subst_rows,subst_dual,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (row_at _ _ _ _ _ _ hi hk)
    (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem first_column (A W X s m j : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m) :
    Γ ⊢[PRAAx] same (col (rightMap (inputs A s m) (lift (TerminalLatticeMixed.orbit X m j) m)
      (s*s) m m) (s*s) zero) (vector (power W s j) s) (s*s) one := by
  have t := col_orbit (Γ := Γ) (repeatMatrix A s) (seed s) (s*s) m zero hm
  ipra_rw [orbit_zero] at t using [subst_same]
  exact chain (slice_same (walk_map _ _ _ _ _ j h) hm)
    (chain (col_product _ _ _ _ _ _ hm) (chain (pre _ _ t) (second_power _ _ _ hs)))

#print axioms at_row
#print axioms first_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
