import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Euclidean squared length of a signed integer column

A column encoded by normalized signed integers has rational quadratic
form equal to the natural sum of the squares of their absolute values. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalSignedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_add natCode_congr)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at combinationAt)
open RationalMatrixAlgebra
open RationalFiniteSum (term subst_term canonical_equal)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (multiply multiply_guard)
open RationalRepresentations (represents_multiply)
open RationalNormalForm (normalize_well_formed)
open SpreadRamifiedDifference (square square_at energy)
open RationalPositiveDefiniteInverse (quadForm bilinearForm)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_square (a : ZT n) :
    Γ ⊢[PRAAx] multiply (normalize a one) (normalize a one) ≐ natCode (zabs a*zabs a) := by
  have rep := normalize_preserves_value (Γ := Γ) a one (le_refl one)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ rep rep) (natCode_represents _)
    (Common.one_le_mul _ _ (le_refl one) (le_refl one)) (le_refl one) (ZT.derive ?_)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,zabs_sq,natEq (one_mul (Γ := Γ) one)]

theorem natural_sum (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      term A (var 0) (Syn.shift x) ≐ natCode (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum A N x ≐ natCode (ap2 (sumF B) N y) := by
  ipra_induct_upto N using [RationalFiniteSum.subst_sum,subst_natCode]
  · have zeroCode : Γ ⊢[PRAAx] natCode zero ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) := by
      apply RationalIntegerNormalization.normalize_integer _ _ _ (le_refl one)
      ipra_lc
    exact (RationalFiniteSum.sum_zero _ _).eqTrans
      (zeroCode.eqSymm.eqTrans (natCode_congr (sum_zero B y).eqSymm))
  · ipra_step [ih,hi] using [RationalFiniteSum.subst_sum,subst_natCode]
    exact (RationalFiniteSum.sum_succ _ _ _).eqTrans
      ((add_congr ih (h.allOpen.wk2.impE hi)).eqTrans
        ((natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm)))

def signedColumn (a : ZB) (V m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift V) (var 0) zero ≐ normalize (a.val (var 0) (Syn.shift x)) one)

theorem signed_norm (a : ZB) (V m x : PTm n) (h : Γ ⊢[PRAAx] signedColumn a V m x) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) V m) (natCode (energy a m x)) := by
  let U := transpose V m one
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine rationalEq_trans (matEq_at (matMul_congr_left V one m one (matMul_id_right U one m))
    pos pos) (rationalEq_of_eq ?_)
  refine (matMul_cell U V one m one zero zero pos pos).eqTrans ?_
  refine natural_sum columnBody (square a) m (columnData V (entry U zero) zero) x ?_
  unfold U
  ipra_enter [hi] using [subst_term,subst_columnData,subst_transpose,subst_entry,subst_natCode]
  ipra_scope i sh Δ shifting [V,m,x]
  have signed := h.allOpen.wk.impE hi
  have tr := transpose_lookup V' m' one zero i (le_refl one) hi
  refine (column_body_at _ _ _ _).eqTrans ((multiply_congr (tr.eqTrans signed) signed).eqTrans ?_)
  rw [square_at]
  exact signed_square _

#print axioms signed_norm

end LeanProofs.IPRA.Analysis.RationalSignedEnergy
