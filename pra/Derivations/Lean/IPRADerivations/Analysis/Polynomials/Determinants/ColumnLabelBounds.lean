import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.BinderTactics

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Row `a` of column `j` of the filling `F`: every cell of the label matrix in the first `sndT F[j]`
columns is below `N`. -/
def columnLabelRangeAt (F N j a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (sndT (entry F j))) ⟶
    lt (cell (Syn.shift (fstT (entry F j))) (Syn.shift a) (var 0)) (Syn.shift N))

/-- Column `j` of the filling `F`: every cell of the leading square block of its label matrix is
below `N`. -/
def columnLabelRange (F N j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (sndT (entry F j))) ⟶
    columnLabelRangeAt (Syn.shift F) (Syn.shift N) (Syn.shift j) (var 0))

/-- All cells of the label matrices of the first `d` columns of the filling `F` are below `N`. -/
def columnsLabelRange (F d N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ columnLabelRange (Syn.shift F) (Syn.shift N) (var 0))

ipra_subst columnLabelRangeAt [subst_up_shift']
ipra_subst columnLabelRange [subst_up_shift']
ipra_subst columnsLabelRange [subst_up_shift']

theorem columns_label_range_at (F d N j a k : PTm n) (h : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (hj : Γ ⊢[PRAAx] lt j d) (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j)))
    (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) : Γ ⊢[PRAAx] lt (cell (fstT (entry F j)) a k) N := by
  have col : Γ ⊢[PRAAx] columnLabelRange F N j := by ipra_elim h at j with [hj] using [columnsLabelRange]
  have row : Γ ⊢[PRAAx] columnLabelRangeAt F N j a := by ipra_elim col at a with [ha] using [columnLabelRange]
  ipra_elim row at k with [hk] using [columnLabelRangeAt]

#print axioms columns_label_range_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout
