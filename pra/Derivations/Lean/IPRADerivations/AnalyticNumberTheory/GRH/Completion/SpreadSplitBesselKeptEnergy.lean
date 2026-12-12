import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelEnergy

/-! Pay for the columns actually removed by a retained projector.
This is independent of which trace test supplied the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (same subst_same read chain pre post flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram product_canonical)
open SpreadGramError (removed subst_removed residual_at unit_cells unit_star unit_right unit_at)
open SpreadSingular (field survivors)
open SpreadRamifiedBudget (accuracy)
open SpreadClassPairing (combination)
open SpreadLevelScale (share share_of_approximation)
open SpreadGramError (sub_congr)
open SpreadMatrixCompression (energy_eq)
open GaussianPositiveRealArithmetic (positive_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retained (D : PTm 2) (p N s A m M y : PTm n) :=
  keep (combination firstRow D (survivors p N s) M (RegularFrame.ideal p N s A m) y) M

theorem retained_share (D : PTm 2) (p N s A m M y H Y d b B : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (u : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (hx : Γ ⊢[PRAAx] same Y (stretch H M d (accuracy b)) M d)
    (cost : Γ ⊢[PRAAx] paid (columns D H (survivors p N s) (RegularFrame.ideal p N s A m)
      M d b y) B M d) :
    let P := retained D p N s A m M y
    Γ ⊢[PRAAx] orthogonal P M ⋏ share (removed P Y M d) M d := by
  have h := share_of_approximation (by ipra_ring) cost
  have e := energy_eq (removed_columns D H Y (survivors p N s) (RegularFrame.ideal p N s A m)
    M d b y hx)
  exact .andI (keep_projection _ _ (ideal_action D p N s A m M y f u))
    (positive_congr (sub_congr (.eqRefl _) e.eqSymm) h)

#print axioms retained_share

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
