import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianCompletedVandermondeProduct
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! Fraction-free column elimination. Right multiplication fixes column zero
and sends each later column Cⱼ to a₀ Cⱼ − aⱼ C₀ for any coefficient list a.
The determinant acquires the factor a₀^m even when a₀ vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianColumnElimination

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCompletedVandermondeProduct (right_delta_dot rowBody row_body_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta table)
open GaussianRationalFiniteProduct (product_split product_singleton product_recode
  product_congr_bounded product_index_congr offset_at)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalarDot scalar_body_at
  deltaSum)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr qsub_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant (belowZeros belowRow diagonalBody diagonal_body_at
  diagonalProduct upper_triangular_det)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open RationalArithmetic (select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m : PTm n}

private def body : PTm 3 :=
  select (eqb (var 1) zero)
    (qsub (qmul (entry (var 2) zero) (delta (var 1) (var 0)))
          (qmul (entry (var 2) (var 1)) (delta zero (var 0))))
    (delta (var 0) (var 1))

def multiplier (a m : PTm n) := table body (succ m) (succ m) a
def eliminate (A a m : PTm n) := matrixProduct A (multiplier a m) (succ m)

ipra_subst multiplier
ipra_subst eliminate

private theorem lookup (a : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (multiplier a m) i j ≐ select (eqb j zero)
      (qsub (qmul (entry a zero) (delta j i)) (qmul (entry a j) (delta zero i)))
      (delta i j) := by
  ipra_table hi hj [body]

private theorem first (a : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] cell (multiplier a m) i zero ≐ delta i zero :=
  (lookup a hi (Order.lt_succ_of_le (zero_le _))).eqTrans
    (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

private theorem triangular (a m : PTm n) : Γ ⊢[PRAAx] belowZeros (multiplier a m) (succ m) := by
  unfold belowZeros belowRow
  ipra_enter [hi,hj,hji]
  ipra_scope j sh Δ
  refine Prf.eqTrans (recode_congr ((lookup _ hi hj).eqTrans ?_)) (recode_eq _ qzero_canonical)
  ipra_cases (eq_or_ne j zero) as [eq,ne] with [hji]
  · exact (select_one _ _ _ (eqb_of_eq eq)).eqTrans
      (delta_unequal _ _ (Order.ne_symm (Common.ne_of_lt hji)))
  · refine (select_zero _ _ _ (eqb_of_ne ne)).eqTrans ?_
    ipra_rw [delta_unequal _ _ (Common.ne_of_lt hji),
      delta_unequal _ _ (Common.ne_of_lt (lt_of_le_of_lt (zero_le _) hji))]
    ipra_gauss_eq

private theorem diagonal (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 diagonalBody (one+i) (multiplier a m) ≐ recode (entry a zero) := by
  have hb : Γ ⊢[PRAAx] lt (one+i) (succ m) :=
    le_congr (by ipra_ring) (.eqRefl _) (Order.succ_le_succ hi)
  have hn := Common.ne_of_lt (Γ := Γ) (show _ ⊢[PRAAx] lt zero (one+i) from le_add_right one i)
  rw [diagonal_body_at]
  refine (lookup a hb hb).eqTrans ((select_zero _ _ _ (eqb_of_ne (Order.ne_symm hn))).eqTrans ?_)
  ipra_rw [delta_equal (one+i) (one+i) (.eqRefl _),delta_unequal _ _ hn]
  ipra_gauss_eq

theorem multiplier_det (a m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (multiplier a m) (succ m) ≐ power (entry a zero) m := by
  let X := multiplier a m
  have head : Γ ⊢[PRAAx] inst2 diagonalBody zero X ≐ qone := by
    rw [diagonal_body_at]
    exact (first a (Order.lt_succ_of_le (zero_le _))).eqTrans (delta_equal _ _ (.eqRefl _))
  refine (upper_triangular_det X _ (triangular a m)).eqTrans
    ((product_index_congr diagonalBody (show Γ ⊢[PRAAx] succ m ≐ one+m by ipra_ring) (.eqRefl X)).eqTrans
      ((product_split _ _ _ _).eqTrans ?_))
  have h := (product_singleton diagonalBody X).eqTrans
    ((recode_congr head).eqTrans (recode_eq _ qone_canonical))
  refine (qmul_congr h (Prf.eqTrans ?_ (product_recode (var 1) m (entry a zero)))).eqTrans ?_
  · refine product_congr_bounded _ _ _ _ _ ?_
    dsimp only [X]
    ipra_enter [hi]
    exact (offset_at diagonalBody one _ _).eqTrans (diagonal _ hi)
  · exact (GaussianRationalFiniteProduct.raw_one_left _).eqTrans
      (recode_eq _ (GaussianRationalFiniteProduct.product_canonical _ _ _))

theorem determinant (A a m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (eliminate A a m) (succ m) ≐
      qmul (power (entry a zero) m) (scalarDet A (succ m)) :=
  (GaussianScalarDeterminantMultiplication.scalar_det_multiply _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (multiplier_det _ _)).eqTrans (qmul_commutative _ _))

theorem pivot_column (A a : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] cell (eliminate A a m) i zero ≐ recode (cell A i zero) := by
  have h := Order.lt_succ_of_le (Γ := Γ) (zero_le m)
  refine (product_lookup _ _ _ _ _ hi h).eqTrans (right_delta_dot _ _ _ _ _ h ?_)
  ipra_enter [hk]
  exact first _ hk

private theorem row_delta (A i : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] deltaSum rowBody (succ m) j (pairT A i) ≐ recode (cell A i j) :=
  (GaussianRationalMatrixFiniteSums.sum_delta _ _ _ _ hj).eqTrans (recode_congr (row_body_at _ _ _))

theorem scaled_column (A a : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j (succ m)) (hne : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (eliminate A a m) i j ≐
      qsub (qmul (entry a zero) (cell A i j)) (qmul (entry a j) (cell A i zero)) := by
  refine (product_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (Prf.eqTrans
    (qsub_congr (qmul_congr (.eqRefl (entry a zero)) (row_delta A i hj))
      (qmul_congr (.eqRefl (entry a j)) (row_delta A i (Order.lt_succ_of_le (zero_le m))))) ?_))
  · unfold scalarDot
    ipra_qsum_congr [hk] with [hj,hne]
    ipra_scope k sh Δ shifting [A,i,a,m,j]
    refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
      ((lookup a' hk hj).eqTrans (select_zero _ _ _ (eqb_of_ne hne)))).eqTrans ?_)
    ipra_rw [row_body_at A' i' k]
    ipra_gauss_eq
  · ipra_gauss_eq

#print axioms multiplier_det
#print axioms determinant
#print axioms pivot_column
#print axioms scaled_column

end LeanProofs.IPRA.Analysis.GaussianColumnElimination
