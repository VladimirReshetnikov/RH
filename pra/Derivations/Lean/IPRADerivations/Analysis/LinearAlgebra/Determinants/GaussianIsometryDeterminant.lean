import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveCancellation
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerOperations
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation

/-! # Determinants of Gaussian isometries

Taking determinants of a pullback introduces the squared norm of the
determinant of the change of basis. An automorphism has determinant of
norm one when the form has full rank or has an inverse up to a positive
natural factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (rightMap_same_matrixProduct)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qzero qmul canonical qmul_canonical)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical scalar_det_congr)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open SpreadCodedKroneckerDeterminant (detPos detNeg detDisc)
open SpreadMatrixTrace (same)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)
open TerminalRowGramChange (adjoint_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normNumerator_pos_of_ne_zero (q : PTm n)
    (hq : Γ ⊢[PRAAx] canonical q)
    (hne : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] le one (normNumerator q) :=
  GaussianRationalFiniteRoots.norm_positive_of_nonzero q hq hne

export GaussianProductCancellation (qmul_cancel_left qmul_eq_one_of_mul_self)

theorem scalarDet_canonical (A m : PTm n) :
    Γ ⊢[PRAAx] canonical (scalarDet A m) :=
  scalar_det_canonical A m

export GaussianKroneckerOperations (scalarCellsEqual_of_same)

theorem scalarDet_of_same (A B m : PTm n)
    (h : Γ ⊢[PRAAx] same A B m m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m :=
  scalar_det_congr A B m (scalarCellsEqual_of_same A B m h)

theorem detDisc_of_scalarDet_eq (A B m : PTm n)
    (h : Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m) :
    Γ ⊢[PRAAx] detDisc A m ≐ detDisc B m := by
  unfold detDisc detPos detNeg
  ipra_congr (monus (RationalSupMetric.numeratorOf (fstT (var 0))).pos
    (RationalSupMetric.numeratorOf (fstT (var 0))).neg : PTm 1) with [h]
    using [RationalSupMetric.numeratorOf, PTm.subst_monus, subst_fstT]

theorem scalarDet_rightMap (A B m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rightMap A B m m m) m ≐ qmul (scalarDet A m) (scalarDet B m) :=
  (scalarDet_of_same _ _ m (rightMap_same_matrixProduct A B m)).eqTrans (scalar_det_multiply A B m)

theorem scalarDet_pull (T X N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (pull T X N) N ≐
      qmul (point (scalarDet X N)) (qmul (scalarDet T N) (scalarDet X N)) := by
  unfold pull
  exact (scalarDet_rightMap (adjoint X N N) (GaussianRationalRightMapRank.rightMap T X N N N) N).eqTrans
    (qmul_congr (adjoint_determinant X N) (scalarDet_rightMap T X N))

theorem coded_isometry_det (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N) :
    Γ ⊢[PRAAx] scalarDet T1 N ≐
      qmul (point (scalarDet X N)) (qmul (scalarDet T N) (scalarDet X N)) :=
  (scalarDet_of_same _ _ N h).eqSymm.eqTrans (scalarDet_pull T X N)

theorem coded_isometry_det_eq_of_unit_norm (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hun : Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone) :
    Γ ⊢[PRAAx] scalarDet T1 N ≐ scalarDet T N :=
  ipra_chain [coded_isometry_det T T1 X N h,
    commute_nested (point (scalarDet X N)) (scalarDet T N) (scalarDet X N),
    qmul_congr (.eqRefl (scalarDet T N)) hun, qmul_one_right (scalarDet T N) (scalarDet_canonical T N)]

theorem coded_isometry_detDisc_eq_of_unit_norm (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hun : Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone) :
    Γ ⊢[PRAAx] detDisc T1 N ≐ detDisc T N :=
  detDisc_of_scalarDet_eq T1 T N (coded_isometry_det_eq_of_unit_norm T T1 X N h hun)

theorem coded_automorphism_det_norm_one (T X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T N N)
    (hne : Γ ⊢[PRAAx] neg (scalarDet T N ≐ qzero)) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have heq : Γ ⊢[PRAAx] qmul (scalarDet T N) (qmul (point (scalarDet X N)) (scalarDet X N)) ≐ scalarDet T N :=
    (commute_nested (point (scalarDet X N)) (scalarDet T N) (scalarDet X N)).eqSymm.eqTrans
      (coded_isometry_det T T X N h).eqSymm
  exact qmul_eq_one_of_mul_self (scalarDet T N) (qmul (point (scalarDet X N)) (scalarDet X N))
    (scalarDet_canonical T N) (qmul_canonical _ _) hne heq

theorem coded_automorphism_det_norm_one_of_rank (T X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T N N)
    (hshape : Γ ⊢[PRAAx] shape T N N)
    (hrank : Γ ⊢[PRAAx] rank T N N ≐ N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone :=
  coded_automorphism_det_norm_one T X N h (scalar_det_nonzero_of_rank T N hshape hrank)

#print axioms coded_isometry_det_eq_of_unit_norm
#print axioms coded_automorphism_det_norm_one_of_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveCancellation (positive_cancel_left)
open GaussianPositiveRealArithmetic (positive positive_congr positive_natural)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open GaussianScalarDeterminant (scalarDet)
open SpreadCodedMatrixAlgebra (matScale matId)
open SpreadCodedSplitNeighborDeterminant
  (scalarDet_canonical scalarDet_of_same scalarDet_rightMap coded_automorphism_det_norm_one)
open SpreadMatrixTrace (same)
open SpreadNeighborTraceForm (pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalarDet_matScale_id (d N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (matScale (naturalPoint d) (matId N) N N) N ≐ naturalPoint (pw d N) :=
  ipra_chain [(scalarDet_of_same _ _ N
    (GaussianKroneckerOperations.diagonal_same_matScale_id (naturalPoint d) N)).eqSymm,
    GaussianScalarDiagonalDeterminant.diagonal_det (naturalPoint d) N N (le_refl N),
    GaussianConstantProduct.natural_power d N]

theorem naturalPoint_ne_qzero {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (naturalPoint a ≐ qzero) :=
  GaussianRationalNaturalScale.natural_point_ne_zero ha

/-- The determinant of a scaled inverse pair is the scale to the dimension. -/
theorem scalarDet_of_scaled_inv {G A d N : PTm n}
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] qmul (scalarDet A N) (scalarDet G N) ≐ naturalPoint (pw d N) :=
  ipra_chain [(scalarDet_rightMap A G N).eqSymm, scalarDet_of_same _ _ N hAG,
    scalarDet_matScale_id d N]

theorem coded_det_nonzero_of_scaled_inv {G A d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] neg (scalarDet G N ≐ qzero) := by
  refine .impI ?_
  refine .impE (naturalPoint_ne_qzero (pw_one_le hd N)).wk ?_
  exact ipra_chain [(scalarDet_of_scaled_inv hAG).wk.eqSymm,
    qmul_congr (.eqRefl _) Prf.hyp0, qmul_zero_right _]

/-- The predicate `positive` (real and nonnegative) transfers across a scaled inverse pair.
Neither matrix needs to have integral entries. -/
theorem positive_det_of_scaled_inv_pos {G A d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hPosA : Γ ⊢[PRAAx] positive (scalarDet A N))
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] positive (scalarDet G N) := by
  have product := scalarDet_of_scaled_inv hAG
  refine positive_cancel_left (scalarDet_canonical A N) (scalarDet_canonical G N) hPosA ?_
    (positive_congr product.eqSymm (positive_natural _))
  refine .impI ?_
  refine .impE (naturalPoint_ne_qzero (pw_one_le hd N)).wk ?_
  exact ipra_chain [product.wk.eqSymm, qmul_congr Prf.hyp0 (.eqRefl _), qmul_zero_left _]

theorem coded_automorphism_det_norm_one_of_scaled_inv {G A U d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hAuto : Γ ⊢[PRAAx] same (pull G U N) G N N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone :=
  coded_automorphism_det_norm_one G U N hAuto (coded_det_nonzero_of_scaled_inv hd hAG)

#print axioms scalarDet_matScale_id
#print axioms scalarDet_of_scaled_inv
#print axioms positive_det_of_scaled_inv_pos
#print axioms coded_det_nonzero_of_scaled_inv
#print axioms coded_automorphism_det_norm_one_of_scaled_inv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes
