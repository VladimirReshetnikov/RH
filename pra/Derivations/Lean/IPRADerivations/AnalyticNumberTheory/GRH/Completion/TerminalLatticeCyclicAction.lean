import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicProgram

/-! Identify the corrected product on the source companion. The
Krylov matrix on the initial unit vector is the identity, so the
intertwining relation determines every entry of the action. -/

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
open TerminalLatticePolynomial (factors corrected vector_root)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open SpreadCodedMatrixAlgebra (rightMap_canonical)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCorrectedElement (element)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_matrix (F D G V m u : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (factors (op (ascending F m) m) D G V m m u)
      (lift (multiplicationMatrix (rows F m) (element (rows F m) D G V m u) m) m) m m := by
  have hs := TerminalCrossScalar.shaped F m (Γ := Γ)
  have b := full_basis (ascending F m) m (Γ := Γ)
  have z := corrected (rows F m) _ (basis m zero) D G V m m u hm (sequence_length _ _ _) hs
    (vector_root _ _ _ _ _ hm (annihilates F m hm))
  have e := TerminalInverseColumn.represented _ _ _ hm hs
    (TerminalCorrectedElement.shaped (rows F m) D G V m u)
  refine flip (chain (flip (rightMap_id_left _ _ _ (lift_canonical _ _))) ?_)
  refine chain (post _ _ (flip b)) (chain (pre _ _ e) (chain z ?_))
  exact chain (pre _ _ b) (rightMap_id_right _ _ _ (rightMap_canonical _ _ _ _ _))

#print axioms action_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
