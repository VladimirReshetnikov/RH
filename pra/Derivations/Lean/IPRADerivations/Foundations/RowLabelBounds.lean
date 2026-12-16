import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.BinderTactics

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Label bounds -/

/-- Row `a` of the row list `V`: every label `pairT V[a] k` with `k < m` is below `N`. -/
def rowLabelsBelowAt (V m N a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (pairT (entry (Syn.shift V) (Syn.shift a)) (var 0)) (Syn.shift N))

/-- Every label `pairT V[a] k` with `a, k < m` is below `N`. -/
def rowLabelsBelow (V m N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rowLabelsBelowAt (Syn.shift V) (Syn.shift m) (Syn.shift N) (var 0))

ipra_subst rowLabelsBelowAt [subst_up_shift']
ipra_subst rowLabelsBelow [subst_up_shift']

theorem row_labels_below_at (V m N a k : PTm n) (h : Γ ⊢[PRAAx] rowLabelsBelow V m N)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx] lt (pairT (entry V a) k) N := by
  have row : Γ ⊢[PRAAx] rowLabelsBelowAt V m N a := by ipra_elim h at a with [ha] using [rowLabelsBelow]
  ipra_elim row at k with [hk] using [rowLabelsBelowAt]

#print axioms row_labels_below_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout
