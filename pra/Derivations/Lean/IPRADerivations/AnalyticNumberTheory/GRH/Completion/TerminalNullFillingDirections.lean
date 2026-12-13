import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerMarked
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

/-! The first site's directions have shape (direction, global row).
Select the filling's global rows and put the direction index in the
column position. This recovers the complete substituted minor matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionSemiFillingSplits (colouredFilling subst_colouredFilling)
open SourceCoefficientReductionUniqueMonomial (heightsWithin subst_heightsWithin)
open private tables_eq_of_cells from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selectedCell : PTm 3 :=
  cell (fstT (var 2)) (var 1) (entry (sndT (var 2)) (var 0))

def selectedDirections (U R h : PTm n) :=
  table selectedCell h h (pairT U R)
ipra_subst selectedDirections [subst_table]

theorem selected_directions_at (U R h a k : PTm n)
    (ha : Γ ⊢[PRAAx] lt a h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (selectedDirections U R h) a k ≐ cell U k (entry R a) := by
  refine (table_lookup selectedCell h h _ a k ha hk).eqTrans ?_
  ipra_eval [selectedCell,subst_cell,subst_entry]

theorem selected_matrix (p F J b A R C K m N d j : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) (hj : Γ ⊢[PRAAx] lt j d) :
    let h := sndT (entry A j)
    Γ ⊢[PRAAx] selectedDirections (kroneckerRows p J b F m N zero) (entry R j) h ≐
      monomialMatrix p F J b (fstT (entry A j)) h := by
  dsimp only
  apply tables_eq_of_cells
  ipra_enter [ha,hk] with [colour,heights,hj] using [subst_colouredFilling,subst_heightsWithin,
    subst_kroneckerRows,subst_table,subst_cell,subst_entry]
  refine (selected_directions_at _ _ _ _ _ ha hk).eqTrans ?_
  refine .eqTrans ?_ (monomial_matrix_at _ _ _ _ _ _ _ _ ha hk).eqSymm
  exact coloured_direction_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ colour heights hj ha hk

theorem selected_determinant (p F S H J b A R C K m N d j : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) (hj : Γ ⊢[PRAAx] lt j d) :
    let h := sndT (entry A j)
    let U := kroneckerRows p J b F m N zero
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections U (entry R j) h) h ≐
      fillingDet p F S H J b (entry A j) := by
  dsimp only
  ipra_rw [selected_matrix p F J b A R C K m N d j colour heights hj] using [subst_liftDet]

#print axioms selected_directions_at
#print axioms selected_matrix
#print axioms selected_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
