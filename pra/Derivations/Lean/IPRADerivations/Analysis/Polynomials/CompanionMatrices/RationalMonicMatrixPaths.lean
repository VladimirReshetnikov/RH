import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixLoop

/-! # Evaluating a family of polynomial matrix paths

Each input cell pairs a list of matrices with an initial column.
All paths use the same quotient, dimension sequence and stage count.
The output table preserves both the address and the path index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.Table (table subst_table table_length table_row_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pathBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let data := entry (entry (sndT (var 2)) (var 0)) (var 1)
  iterate (fstT a) (sndT a) (fstT b) (fstT data) (sndT data) (sndT b)

def paths (F m W t L P : PTm n) :=
  table pathBody (length L) P (pairT (pairT (pairT F m) (pairT W t)) L)

ipra_subst paths [subst_table,subst_length,subst_pairT]

theorem paths_length (F m W t L P : PTm n) :
    Γ ⊢[PRAAx] length (paths F m W t L P) ≐ length L :=
  table_length _ _ _ _

theorem paths_count (F m W t L P k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length L)) :
    Γ ⊢[PRAAx] length (entry (paths F m W t L P) k) ≐ P :=
  table_row_length _ _ _ _ _ hk

theorem paths_at (F m W t L P k p : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (length L)) (hp : Γ ⊢[PRAAx] lt p P) :
    Γ ⊢[PRAAx] entry (entry (paths F m W t L P) k) p ≐
      iterate F m W (fstT (entry (entry L k) p)) (sndT (entry (entry L k) p)) t := by
  ipra_table hk hp [pathBody,subst_iterate,subst_entry]

#print axioms subst_paths
#print axioms paths_length
#print axioms paths_count
#print axioms paths_at

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
