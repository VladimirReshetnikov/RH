import IPRADerivations.Algebra.FiniteAlgebra.RationalBasisProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Contribution of a single left coordinate to a rational product

A row of the multiplication table acts by the corresponding basis
element, scaled by the left coordinate. No algebra laws on the table
or normality of the coded inputs are required. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalFiniteFubini (row)
open RationalSumLinearity (sum_homogeneous scaled_term)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (multiply_one_left multiply_recode_left)
open GaussianRationalSyntheticBounds (natCode_congr)
open private rationalBody term_at from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
open private basis_coordinate_row from IPRADerivations.Algebra.FiniteAlgebra.RationalBasisProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_row_basis (T m X Y i l : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X Y l) ≐
      multiply (entry X i) (entry (rationalProduct T m (rationalBasis m i) Y) l) := by
  have basis := (rational_product_at T m (rationalBasis m i) Y l hl).eqTrans
    (basis_coordinate_row _ _ _ _ _ hi)
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) basis.eqSymm)
  refine Prf.eqTrans ?_ (sum_homogeneous (GaussianRationalFubini.rowBody rationalBody) _ _ _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hi] using [subst_entry,subst_pairT,data,subst_rationalBasis]
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  simp only [RationalFiniteSum.term,GaussianRationalFubini.row_body_at]
  refine (term_at _ _ _ _ (var 0) _).eqTrans ((multiply_associative _ _ _).eqTrans ?_)
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (term_at _ _ _ _ (var 0) _).eqSymm)
  have z := (rational_basis_at _ _ _ hi).eqTrans (natCode_congr (eqb_of_eq (.eqRefl _)))
  exact (multiply_recode_left _ _).eqSymm.eqTrans
    (multiply_congr ((multiply_congr z (.eqRefl _)).eqTrans (multiply_one_left _)).eqSymm (.eqRefl _))

#print axioms product_row_basis

end LeanProofs.IPRA.Algebra.FiniteAlgebra
