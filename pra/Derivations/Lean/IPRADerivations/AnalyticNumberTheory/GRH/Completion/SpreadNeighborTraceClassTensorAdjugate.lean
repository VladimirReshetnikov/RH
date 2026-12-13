import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionDiscriminant

/-! Take the tensor of the two integral adjugates. Its product with the tensor of the forms is scalar on every index pair. -/

set_option autoImplicit false
set_option maxHeartbeats 233000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadNeighborKronecker (kron subst_kron read_pair outer inner)
open SpreadMatrixTrace (same subst_same read)

variable {a b t : PTm n}

open SpreadNeighborAdjugate (adjugate subst_adjugate integral_adjugate identity)
open SpreadNeighborDiscriminantMatrix (diagonal_at)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul natural_point_one natural_point_zero)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal diagonal_lookup weight_upper)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open SpreadNeighborCyclotomic (digit_delta)

theorem delta_digit (i j : PTm n) :
    Γ ⊢[PRAAx] delta i j ≐ naturalPoint (eqb i j) := by
  ipra_rcases eq_or_ne i j as e | e
  · ipra_rw [eqb_of_eq e] using [subst_naturalPoint]
    exact (delta_equal _ _ e).eqTrans natural_point_one.eqSymm
  ipra_rw [eqb_of_ne e] using [subst_naturalPoint]
  exact (delta_unequal _ _ e).eqTrans natural_point_zero.eqSymm

theorem delta_product (i j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (delta (quo i b) (quo j b)) (delta (rem i b) (rem j b)) ≐ delta i j := by
  refine (qmul_congr (delta_digit _ _) (delta_digit _ _)).eqTrans
    ((natural_point_mul _ _).eqTrans (Prf.eqTrans ?_ (delta_digit _ _).eqSymm))
  ipra_congr (naturalPoint (var 0) : PTm 1) with [digit_delta i j hb] using [subst_naturalPoint]

def left (A B a b : PTm n) := kron (adjugate A a) (adjugate B b) a b a b
ipra_subst left [subst_kron,subst_adjugate]

theorem adjugate_cell (A : PTm n) (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j a) :
    Γ ⊢[PRAAx] cell (rightMap (adjugate A a) A a a a) i j ≐
      qmul (scalarDet A a) (delta i j) :=
  (read (SpreadNeighborAdjugate.identity A a) hi hj).eqTrans (diagonal_at _ hi hj)

theorem scalar_cell (A B : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i (b*a)) (hj : Γ ⊢[PRAAx] lt j (b*a)) :
    Γ ⊢[PRAAx] cell (matrixProduct (left A B a b) (kron A B a b a b) (b*a)) i j ≐
      qmul (delta i j) (qmul (scalarDet A a) (scalarDet B b)) := by
  refine (product_lookup _ _ _ _ _ hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((tensor_product _ _ _ _ hb hi hj).eqTrans ?_))
  exact (qmul_congr (adjugate_cell _ (outer hb hi) (outer hb hj))
    (adjugate_cell _ (inner _ hb) (inner _ hb))).eqTrans
      ((products _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (delta_product _ _ hb)).eqTrans
        (qmul_commutative _ _)))

theorem tensor_scalar {A B s t : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] scalarDet A a ≐ naturalPoint s) (hc : Γ ⊢[PRAAx] scalarDet B b ≐ naturalPoint t) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (left A B a b) (kron A B a b a b) (b*a))
      (diagonal (naturalPoint (s*t)) (b*a) (b*a)) (b*a) := by
  ipra_enter [hi,hj] with [hb,ha,hc] using [subst_scalarDet,subst_matrixProduct,subst_left,subst_kron,
    subst_diagonal,subst_naturalPoint,subst_valueEqual,subst_cell]
  exact value_equal_of_code ((scalar_cell _ _ hb hi hj).eqTrans ((qmul_congr (.eqRefl _)
    (((qmul_congr ha hc).eqTrans (natural_point_mul _ _)).eqTrans (weight_upper _ _ _ hi).eqSymm)).eqTrans
      (diagonal_lookup _ _ _ _ _ hi hj).eqSymm))

#print axioms scalar_cell
#print axioms tensor_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
