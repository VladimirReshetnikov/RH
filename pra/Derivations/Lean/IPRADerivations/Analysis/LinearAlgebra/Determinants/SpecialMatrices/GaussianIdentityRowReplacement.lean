import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnReplacement

/-! # Replacing one row of the identity

Only the diagonal entry of the replacement row contributes to the
determinant. All other rows need only agree with the identity in value. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.GaussianIdentityRowReplacement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_symm)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarColumnReplacement (factor)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantDeficiency (changeColumn subst_changeColumn lookup)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open RationalArithmetic (select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m s i j : PTm n}

def identityRow (A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ delta (Syn.shift i) (var 0))

def exceptRow (A m s : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift s) ⟶
    identityRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst identityRow [subst_recode,subst_cell,subst_delta]
ipra_subst exceptRow [subst_identityRow]

theorem off (h : Γ ⊢[PRAAx] exceptRow A m s) (hi : Γ ⊢[PRAAx] lt i m)
    (ne : Γ ⊢[PRAAx] neg (i ≐ s)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ delta i j := by
  ipra_elim h at i with [hi,ne] using [exceptRow,subst_identityRow]
    at j with [hj] using [identityRow,subst_recode,subst_cell,subst_delta]

theorem determinant (hs : Γ ⊢[PRAAx] lt s m) (h : Γ ⊢[PRAAx] exceptRow A m s) :
    Γ ⊢[PRAAx] scalarDet A m ≐ recode (cell A s s) := by
  refine (scalar_det_transpose A m).eqSymm.eqTrans
    ((scalar_det_congr _ _ _ ?_).eqTrans (factor (entry A s) m s hs))
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hj,hi] with [h] using [subst_exceptRow,subst_valueEqual,subst_cell,
    subst_changeColumn,subst_entry,subst_transpose]
  ipra_scope [j,i] sh Δ shifting [A,m,s]
  apply equal_values_of_recode_equal
  have a := transpose_lookup A' m' m' j i hj hi
  have b := lookup (entry A' s') m' s' j i hj hi
  ipra_cases eq_or_ne i s' as [e,ne] with [a,b,h,hi,hj]
  · exact recode_congr ((a.eqTrans (cell_congr (.eqRefl _) e (.eqRefl _))).eqTrans
      (b.eqTrans (select_one _ _ _ (eqb_of_eq e))).eqSymm)
  · refine ((recode_congr a).eqTrans (off h hi ne hj)).eqTrans ?_
    exact ((recode_congr (b.eqTrans (select_zero _ _ _ (eqb_of_ne ne)))).eqTrans
      ((recode_eq _ (delta_canonical _ _)).eqTrans (delta_symm _ _))).eqSymm

#print axioms subst_identityRow
#print axioms subst_exceptRow
#print axioms off
#print axioms determinant

end LeanProofs.IPRA.Analysis.GaussianIdentityRowReplacement
