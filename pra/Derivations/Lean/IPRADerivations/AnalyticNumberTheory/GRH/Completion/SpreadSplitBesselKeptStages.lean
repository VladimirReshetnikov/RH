import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCoisometryComposition

/-! Construct a compression in two stages. The second stage
only has to realize the second projector on the first retained
space. Its defining Gram identity has size K instead of M. -/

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
open SpreadInducedAction (coisometry induced commutes intertwines)
open SpreadMatrixTrace (assoc reverse_product)
open SpreadCoisometryComposition (coisometry_comp)
open SpreadClassPairing (combination)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stages (S T P Q K L M : PTm n)
    (hs : Γ ⊢[PRAAx] coisometry S K M) (ht : Γ ⊢[PRAAx] coisometry T L K)
    (first : Γ ⊢[PRAAx] same (gram S K M) P M M)
    (second : Γ ⊢[PRAAx] same (gram T L K) (induced S Q K M) K K)
    (c : Γ ⊢[PRAAx] commutes P Q M) :
    let R := rightMap T S L K M
    Γ ⊢[PRAAx] coisometry R L M ⋏ same (gram R L M) (rightMap P Q M M M) M M := by
  intro R
  have e : Γ ⊢[PRAAx] commutes Q (gram S K M) M :=
    chain (pre Q M first) (chain (flip c) (post Q M (flip first)))
  have bridge := chain (flip (assoc (adjoint T L K) T S K L K M))
    (chain (post S M second) (intertwines S Q K M hs e))
  have finish := chain (flip (assoc (adjoint S K M) S Q M K M M)) (post Q M first)
  exact .andI (coisometry_comp ht hs) (chain (post R M (reverse_product T S L K M))
    (chain (assoc (adjoint S K M) (adjoint T L K) R M K L M)
      (chain (pre (adjoint S K M) M bridge) finish)))

theorem keep_pair (X D W E : PTm 2) (G H M x y w z : PTm n)
    (c : Γ ⊢[PRAAx] commuting E D H G M z y) :
    Γ ⊢[PRAAx] commutes (keep (combination X D G M x y) M) (keep (combination W E H M w z) M) M :=
  keep_commutes _ _ _ (combination_commutes W E _ _ _ _ _
    (stable_keep X D E _ _ _ _ _ _ c))

#print axioms stages
#print axioms keep_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
