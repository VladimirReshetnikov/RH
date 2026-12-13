import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeTable

/-! Kronecker products commute with right maps, adjoints and pullbacks at
variable square dimensions. This exposes the coordinates of the binary split
inside the tower lattice without flattening the cyclotomic matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
variable {A B C D X Y m u : PTm n}

open GaussianRationalConjugation (point_congr point_mul)

theorem flat_lt {a b : PTm n} (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b u) :
    Γ ⊢[PRAAx] lt (u*a+b) (m*u) := by
  have t := mul_le_mul_left u ha
  ipra_le! with [hb,t]

theorem tensor_congr {A' B' X' : PTm n}
    (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (hx : Γ ⊢[PRAAx] same X' X (m*u) (m*u))
    (ha : Γ ⊢[PRAAx] same A' A m m) (hb : Γ ⊢[PRAAx] same B' B u u) :
    Γ ⊢[PRAAx] isKron X' A' B' m m u u := by
  unfold isKron isKronRow
  ipra_enter [hi,hr,hj,hs] with [h,hx,ha,hb]
    using [subst_isKron,subst_same,subst_cell,subst_qmul]
  exact (read hx (flat_lt hi hr) (flat_lt hj hs)).eqTrans
    ((isKron_read h hi hr hj hs).eqTrans
      (qmul_congr (read ha hi hj) (read hb hr hs)).eqSymm)

theorem tensor_product (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (g : Γ ⊢[PRAAx] isKron Y C D m m u u) :
    Γ ⊢[PRAAx] isKron (rightMap X Y (m*u) (m*u) (m*u))
      (rightMap A C m m m) (rightMap B D u u u) m m u u :=
  tensor_congr (matrixProduct_of_isKron h g) (rightMap_same_matrixProduct _ _ _)
    (rightMap_same_matrixProduct _ _ _) (rightMap_same_matrixProduct _ _ _)

theorem tensor_star (h : Γ ⊢[PRAAx] isKron X A B m m u u) :
    Γ ⊢[PRAAx] isKron (adjoint X (m*u) (m*u)) (adjoint A m m) (adjoint B u u) m m u u := by
  unfold isKron isKronRow
  ipra_enter [hi,hr,hj,hs] with [h] using [subst_isKron,subst_adjoint,subst_cell,subst_qmul]
  exact (adjoint_at _ _ _ _ _ (flat_lt hj hs) (flat_lt hi hr)).eqTrans
    ((point_congr (isKron_read h hj hs hi hr)).eqTrans
      ((point_mul _ _).eqTrans (qmul_congr (adjoint_at _ _ _ _ _ hj hi)
        (adjoint_at _ _ _ _ _ hs hr)).eqSymm))

theorem tensor_pull (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (g : Γ ⊢[PRAAx] isKron Y C D m m u u) :
    Γ ⊢[PRAAx] isKron (pull X Y (m*u)) (pull A C m) (pull B D u) m m u u :=
  tensor_product (tensor_star g) (tensor_product h g)

#print axioms tensor_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
