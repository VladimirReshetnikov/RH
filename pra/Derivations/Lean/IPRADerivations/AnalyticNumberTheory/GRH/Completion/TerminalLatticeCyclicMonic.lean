import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicAction

/-! One local monic equation for multiplication by the charged
element implies integrality of every mixed trace. The source
companion already satisfies an integral equation. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (companion unit next_column last_column subst_companion subst_unit)
open TerminalLatticeBlocks (slice_same)
open TerminalLatticeKrylov (col col_at col_product subst_col columns subst_columns column_at
  reversed subst_reversed orbit subst_orbit orbit_zero orbit_succ)
open TerminalCrossScalar (rows subst_rows)
open SpreadCodedMatrixAlgebra (matId subst_matId canonicalCells subst_canonicalCells
  rightMap_id_right rightMap_id_left same_refl)
open TerminalLatticeApprox (lift_canonical)
open TerminalLatticeJoint (lift_unit)
open TerminalLatticePolynomial (central subst_central power power_canonical power_central power_on
  polynomial polynomial_on polynomial_canonical polynomial_central annihilator)
open TerminalLatticeKrylov (transition down reverse_product)
open TerminalLatticeBlocks (ascending coefficient_column)
open TerminalLatticePolynomial (adjusted)
open TerminalLatticeSource (integers)
open TerminalLatticeBlocks (satisfiesMonic generator_monic power_same scaled_model commutation)
open TerminalLatticeJoint (localTrace localLine subst_localTrace subst_localLine monic_traces subst_mixed)
open TerminalIndexSplit (dilate)
open TerminalCorrectedElement (element)
open RationalMonicScalarNorm (multiplicationMatrix)
open SpreadMatrixTrace (trace_eq)
open SpreadCodedPAdicIntegrality (subst_qIntegral)
open private integral_of_den_one from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_generator (p F m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (q : Γ ⊢[PRAAx] integers F m) :
    Γ ⊢[PRAAx] satisfiesMonic p (companion (ascending F m) m) m := by
  refine generator_monic _ _ _ _ hp hm (annihilates F m hm) ?_
  unfold TerminalWeightedLocal.coefficients
  ipra_enter [hi] with [hp] using [Fermat.subst_prime]
  exact TerminalWeightedLocal.ordinary _ _ hp (integral_of_den_one _ _ hp (q.allOpen.wk.impE hi))

theorem replace_product (p A W Y m b L : PTm n)
    (e : Γ ⊢[PRAAx] same W Y m m)
    (t : Γ ⊢[PRAAx] localTrace p A W m b L) :
    Γ ⊢[PRAAx] localTrace p A Y m b L := by
  unfold localTrace localLine
  ipra_enter [hj,hi] with [e,t] using [subst_same,subst_localTrace]
  ipra_scope [j,i] sh Δ shifting [A,m]
  ipra_specialize t at j as r with [hj] using [localTrace,subst_localLine]
  ipra_specialize r at i as q with [hi] using [localLine,subst_qIntegral,subst_mixed]
  exact qDivisible_congr _ _ (trace_eq (pre (power A' m' i) m' (power_same e j))) q

theorem product_traces (p c F D G V m u b L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (q : Γ ⊢[PRAAx] integers F m)
    (w : Γ ⊢[PRAAx] satisfiesMonic p (dilate c
      (multiplicationMatrix (rows F m) (element (rows F m) D G V m u) m) m) m) :
    Γ ⊢[PRAAx] localTrace p (op (ascending F m) m)
      (adjusted c (op (ascending F m) m) D G V m m u) m b L := by
  have z := action_matrix F D G V m u hm
  have a := local_generator p F m hp hm q
  exact replace_product _ _ _ _ _ _ _ (flip (scaled_model c _ _ _ _ _ _ _ _ z))
    (monic_traces _ _ _ _ _ _ hp (commutation c _ _ _ _ _ _ _ _ z) a w)

#print axioms local_generator
#print axioms replace_product
#print axioms product_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
