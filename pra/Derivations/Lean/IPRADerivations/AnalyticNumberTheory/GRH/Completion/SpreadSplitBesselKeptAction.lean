import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptCommute

/-! At one split prime it suffices to check commuting actions
before forming the weighted sum or subtracting it from the identity. -/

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
open SpreadClassPairing (combination subst_combination)
open SpreadSingular (field survivors)
open SpreadRamifiedBudget (accuracy)
open SpreadLevelScale (share)
open SpreadInducedAction (commutes subst_commutes stable subst_stable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commuting (U D : PTm 2) (G S M z y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ stable D (inst2 U (var 0) (Syn.shift z))
    (Syn.shift S) (Syn.shift M) (Syn.shift y))

def retainedTests (U : PTm 2) (P G M d z Y : PTm n) :=
  stable U P G M z ⋏ orthogonal P M ⋏ share (removed P Y M d) M d

theorem stable_keep (X D U : PTm 2) (S G M x y z : PTm n)
    (h : Γ ⊢[PRAAx] commuting U D G S M z y) :
    Γ ⊢[PRAAx] stable U (keep (combination X D S M x y) M) G M z := by
  unfold stable
  ipra_enter [hi] using [subst_commutes,subst_keep,subst_combination]
  exact keep_commutes _ _ _ (combination_commutes X D _ _ _ _ _ (h.allOpen.wk.impE hi))

theorem retained_tests (U D : PTm 2) (p N s A m M y H Y d b B G z : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (u : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (c : Γ ⊢[PRAAx] commuting U D G (survivors p N s) M z y)
    (hx : Γ ⊢[PRAAx] same Y (stretch H M d (accuracy b)) M d)
    (cost : Γ ⊢[PRAAx] paid (columns D H (survivors p N s) (RegularFrame.ideal p N s A m)
      M d b y) B M d) :
    Γ ⊢[PRAAx] retainedTests U (retained D p N s A m M y) G M d z Y :=
  .andI (stable_keep firstRow D U _ _ _ _ _ _ c)
    (retained_share D p N s A m M y H Y d b B f u hx cost)

#print axioms stable_keep
#print axioms retained_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
