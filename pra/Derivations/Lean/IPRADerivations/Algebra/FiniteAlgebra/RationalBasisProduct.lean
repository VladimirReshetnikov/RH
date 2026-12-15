import IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm

/-! # Reading one coordinate after left multiplication by a basis element

For the fixed input basis index and output coordinate, a single row of
the tensor determines the result. If this row is a Kronecker delta, the
product simply normalizes the selected input coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding
  (basisProductEntry subst_basisProductEntry)
open LeanProofs.IPRA.Analysis
open RationalFiniteFubini (row rowSumBody row_sum_at)
open RationalFiniteSum (sum_well_formed)
open RationalSumSingle (sum_value supportedAt)
open RationalArithmetic (recode recode_guard)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_recode_left)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open private rationalBody term_at from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem off_row (T m k Y i l : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] row rationalBody i m (data T (rationalBasis m k) Y l) ≐
      RationalGaussianEmbedding.scalarZero := by
  refine RationalSumZero.sum_of_zero _ _ _ ?_
  ipra_enter [_hj] with [hi,ne] using [subst_inst2,subst_pairT,data,subst_rationalBasis,
    RationalGaussianEmbedding.subst_scalarZero]
  have z := (rational_basis_at _ _ _ hi).eqTrans (natCode_congr (eqb_of_ne ne))
  refine (term_at _ _ _ _ (var 0) _).eqTrans ?_
  exact (multiply_congr ((multiply_congr z (.eqRefl _)).eqTrans
    (multiply_zero_left _)) (.eqRefl _)).eqTrans (multiply_zero_left _)

private theorem basis_coordinate_row (T m k Y l : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rationalCoordinate T m (rationalBasis m k) Y l ≐
      row rationalBody k m (data T (rationalBasis m k) Y l) := by
  refine sum_value (rowSumBody rationalBody) m k _ _ hk ?_ (row_sum_at _ _ _ _)
    (sum_well_formed _ _ _)
  unfold supportedAt
  ipra_enter [hi,ne] using [subst_inst2,subst_pairT,data,subst_rationalBasis,
    RationalGaussianEmbedding.subst_scalarZero]
  exact (row_sum_at _ _ _ _).eqTrans (off_row _ _ _ _ _ _ hi ne)

def selectsCoordinate (T m k l j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    basisProductEntry (Syn.shift T) (Syn.shift k) (var 0) (Syn.shift l) ≐ eqb (var 0) (Syn.shift j))
ipra_subst selectsCoordinate [subst_basisProductEntry,subst_eqb,Syn.subst_shift,Syn.shift_subst]

theorem basis_product_select (T m k Y l j : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] selectsCoordinate T m k l j) :
    Γ ⊢[PRAAx] entry (rationalProduct T m (rationalBasis m k) Y) l ≐ recode (entry Y j) := by
  refine (rational_product_at _ _ _ _ _ hl).eqTrans ((basis_coordinate_row _ _ _ _ _ hk).eqTrans
    (sum_value (GaussianRationalFubini.rowBody rationalBody) m j _ _ hj ?_ ?_ (recode_guard _)))
  · unfold supportedAt
    ipra_enter [hi,ne] using [subst_inst2,subst_pairT,data,subst_rationalBasis,
      RationalGaussianEmbedding.subst_scalarZero]
    have z := (h.allOpen.wk.wk.impE hi).eqTrans (eqb_of_ne ne)
    exact (term_at _ _ _ _ (var 0) _).eqTrans
      ((multiply_congr (.eqRefl _) (natCode_congr z)).eqTrans (multiply_zero_right _))
  · have e : Γ ⊢[PRAAx] basisProductEntry T k j l ≐ eqb j j := by
      ipra_elim h at j with [hj] using [selectsCoordinate,subst_basisProductEntry,subst_eqb]
    have a := (rational_basis_at m k k hk).eqTrans (natCode_congr (eqb_of_eq (.eqRefl _)))
    rw [GaussianRationalFubini.row_body_at]
    exact (term_at T (rationalBasis m k) Y k j l).eqTrans
      ((multiply_congr ((multiply_congr a (.eqRefl _)).eqTrans (multiply_one_left _))
        (natCode_congr (e.eqTrans (eqb_of_eq (.eqRefl _))))).eqTrans
          ((multiply_recode_left _ _).eqTrans (multiply_one_right _)))

#print axioms basis_product_select

end LeanProofs.IPRA.Algebra.FiniteAlgebra
