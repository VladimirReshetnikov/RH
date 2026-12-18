import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianColumnContraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixTrace
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianRationalCharacteristicPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! # A trace recurrence for column replacements in the characteristic matrix

Let D(Z,B) sum the determinants obtained by taking one column from B
and the others from Z. For Z = zI − A, column linearity gives
z D(Z,B) = D(Z,AB) + det(Z) tr(B), even when Z is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open GaussianColumnLinearity (insertColumn subst_insertColumn determinant_linear
  determinant_product_column relation)
open GaussianCompletedVandermondeProduct (left_delta_dot deltaRow)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCharacteristicPolynomial (shiftedTable subst_shiftedTable shifted_lookup
  shiftedWeight)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul qadd qmul_canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct scalarDot
  subst_scalarData scalar_body_at product_lookup)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

def data (A B m : PTm n) := pairT A (pairT B m)
def body : PTm 2 :=
  let m := sndT (sndT (var 1))
  scalarDet (insertColumn (fstT (var 1)) (fstT (sndT (var 1))) m (var 0)) m
def variation (A B m : PTm n) := sum body m (data A B m)

ipra_subst data
ipra_subst variation [subst_sum,subst_data]

theorem body_at (A B m j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (data A B m) ≐ scalarDet (insertColumn A B m j) m := by
  ipra_eval [body,data]

private theorem unit_dot (B j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot (identityTable m) B m i j ≐ GaussianTranslatedNonconstant.recode (cell B i j) := by
  apply left_delta_dot _ _ _ _ _ hi
  unfold deltaRow
  ipra_enter [ht] with [hi] using [subst_identityTable]
  exact identity_lookup _ _ _ hi ht

private theorem summand (A B z j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt j m) (s : PTm n) :
    Γ ⊢[PRAAx] qmul z (qmul (cell (identityTable m) i j) (cell B j s)) ≐
      qadd (qmul (cell A i j) (cell B j s)) (qmul (cell (shiftedTable A m z) i j) (cell B j s)) := by
  refine (qmul_associative z (cell (identityTable m) i j) (cell B j s)).eqSymm.eqTrans
    (Prf.eqTrans ?_ (distribute_right (cell A i j) (cell (shiftedTable A m z) i j) (cell B j s)))
  refine qmul_congr ?_ (.eqRefl _)
  refine (qmul_congr (.eqRefl _) (identity_lookup _ _ _ hi ht)).eqTrans ?_
  exact (add_sub_right (cell A i j) _ (qmul_canonical _ _)).eqSymm.eqTrans
    (qadd_congr (.eqRefl _) (shifted_lookup A _ z _ _ hi ht).eqSymm)

theorem shift_mul (A B z : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] qmul z (cell B i j) ≐ qadd (cell (matrixProduct A B m) i j)
      (cell (matrixProduct (shiftedTable A m z) B m) i j) := by
  refine (qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (unit_dot B j hi).eqSymm).eqTrans (Prf.eqTrans ?_
      (qadd_congr (product_lookup A B _ _ _ hi hj) (product_lookup (shiftedTable A m z) B _ _ _ hi hj)).eqSymm))
  ipra_qsum_congr [ht] with [hi] using [scalarDot,subst_scalarData,subst_identityTable,subst_shiftedTable]
  ipra_scope t sh Δ shifting [A,B,z,j]
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans
    ((summand A' B' z' t hi ht j').eqTrans
      (qadd_congr (scalar_body_at _ _ _ _ _) (scalar_body_at _ _ _ _ _)).eqSymm)

theorem column_step (A B z : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    let Z := shiftedTable A m z
    Γ ⊢[PRAAx] qmul z (scalarDet (insertColumn Z B m j) m) ≐
      qadd (scalarDet (insertColumn Z (matrixProduct A B m) m j) m)
        (qmul (scalarDet Z m) (cell B j j)) := by
  intro Z
  refine (determinant_linear Z hj (C := matrixProduct A B m)
    (D := matrixProduct Z B m) ?_).eqTrans (qadd_congr (.eqRefl _) (determinant_product_column Z B hj))
  unfold relation Z
  ipra_enter [hi] with [hj] using [subst_matrixProduct,subst_shiftedTable]
  exact shift_mul _ _ _ hi hj

theorem recurrence (A B m z : PTm n) :
    let Z := shiftedTable A m z
    Γ ⊢[PRAAx] qmul z (variation Z B m) ≐
      qadd (variation Z (matrixProduct A B m) m) (qmul (scalarDet Z m) (trace B m)) := by
  dsimp only
  ipra_qsum_congr [hj] using [variation,trace,subst_data,subst_matrixProduct,subst_scalarDet,
    subst_shiftedTable]
  ipra_scope j sh Δ shifting [A,B,z]
  exact (qmul_congr (.eqRefl _) (body_at _ _ _ _)).eqTrans
    ((column_step A' B' z' hj).eqTrans
      (qadd_congr (body_at _ _ _ _) (.eqRefl _)).eqSymm)

#print axioms body_at
#print axioms shift_mul
#print axioms column_step
#print axioms recurrence

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
