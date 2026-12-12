import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptCompress

/-! Two independent split levels. Give the first Gram on the
ambient space and the second on the first retained coordinates.
The original group programs and ideals determine both tests. -/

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
open SpreadInducedAction (coisometry)
open SpreadSingular (survivors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_stages (D E : PTm 2) (p N s A m y q V t B l z S T K L M : PTm n)
    (c : Γ ⊢[PRAAx] commuting E D (survivors q V t) (survivors p N s) M z y)
    (hs : Γ ⊢[PRAAx] coisometry S K M) (ht : Γ ⊢[PRAAx] coisometry T L K)
    (first : Γ ⊢[PRAAx] same (gram S K M) (retained D p N s A m M y) M M)
    (second : Γ ⊢[PRAAx] same (gram T L K)
      (retained (amplitude E) q V t B l K (frameData (adjoint S K M) M K z)) K K) :
    let P := retained D p N s A m M y
    let Q := retained E q V t B l M z
    let R := rightMap T S L K M
    Γ ⊢[PRAAx] coisometry R L M ⋏ same (gram R L M) (rightMap P Q M M M) M M := by
  intro P Q R
  exact stages S T P Q K L M hs ht first
    (chain second (compressed_keep firstRow E S _ _ _ _ _ hs))
    (keep_pair firstRow D firstRow E _ _ _ _ _ _ _ c)

#print axioms retained_stages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
