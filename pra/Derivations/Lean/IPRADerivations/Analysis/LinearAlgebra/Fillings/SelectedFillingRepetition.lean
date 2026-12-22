import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingSelectedSpecialization
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRepeatedRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! # Repeated row labels in a selected filling

A single column that uses the same row twice kills the entire product
at every scalar substitution. The column choices may be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.SelectedFillingRepetition

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSelectedSpecialization
  (selectLabels subst_selectLabels selected_label_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialMinor
  (scalarTable subst_scalarTable scalar_at exponentAt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialProduct
  (fillingValue scalarBody scalar_column_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantRepeatedRows (equalRows scalar_det_zero_of_ordered_equal_rows)
open GaussianRationalHorner (qzero)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianRationalProductAlgebra (product_zero_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_zero_of_repeat (E P R b h z i j : PTm n)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j h)
    (dup : Γ ⊢[PRAAx] entry P i ≐ entry P j) :
    Γ ⊢[PRAAx] scalarDet (scalarTable (selectLabels E P R h) b h z) h ≐ qzero := by
  refine scalar_det_zero_of_ordered_equal_rows _ _ _ _ ij hj ?_
  have hi := lt_of_lt_of_le ij (le_of_lt hj)
  unfold equalRows
  ipra_enter [hk] with [hi,hj,dup] using [subst_entry,subst_valueEqual,subst_cell,
    subst_scalarTable,subst_selectLabels]
  ipra_scope k sh Δ shifting [E,P,R,b,h,z,i,j]
  let T := selectLabels E' P' R' h'
  refine value_equal_of_code ((scalar_at T b' h' z' i' k hi hk).eqTrans
    (Prf.eqTrans ?_ (scalar_at T b' h' z' j' k hj hk).eqSymm))
  unfold T exponentAt
  ipra_rw [selected_label_at E' P' R' h' i' k hi hk,
    selected_label_at E' P' R' h' j' k hj hk,dup]
    using [subst_power,pw,subst_cell,subst_entry]

theorem filling_zero_of_repeat (b z : PTm n) {F d c E P R h i j : PTm n}
    (hc : Γ ⊢[PRAAx] lt c d)
    (selected : Γ ⊢[PRAAx] entry F c ≐ pairT (selectLabels E P R h) h)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j h)
    (dup : Γ ⊢[PRAAx] entry P i ≐ entry P j) :
    Γ ⊢[PRAAx] fillingValue F b d z ≐ qzero := by
  unfold fillingValue
  refine product_zero_at scalarBody d c (pairT F (pairT b z)) hc ((scalar_column_at F b c z).eqTrans ?_)
  ipra_rw [selected.fstE,selected.sndE] using [subst_scalarTable,subst_scalarDet]
  exact scalar_zero_of_repeat E P R b h z i j ij hj dup

#print axioms scalar_zero_of_repeat
#print axioms filling_zero_of_repeat

end LeanProofs.IPRA.Analysis.SelectedFillingRepetition
