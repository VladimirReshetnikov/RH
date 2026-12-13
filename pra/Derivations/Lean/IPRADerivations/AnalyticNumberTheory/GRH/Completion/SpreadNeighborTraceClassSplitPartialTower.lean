import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialModel

/-! Compute the two residual bases of the ordinary tower at
the literal totient dimension. The second is the integral conductor
multiple of the rational inverse of the cyclotomic trace matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalNaturalScale (naturalPoint)
open SpreadNeighborSplitWeak (width modulus tower_width gram neighbor model_precision tower_integral)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth iterForm iterInv iterModulus iter_spec)
open SpreadCodedTowerHenselSeed
  (self_adjoint_congr_dim self_adjoint_iter matIntegral_congr_dim matIntegral_of_integerCells
   point_naturalPoint rightMap_scale_id_congr rightMap_scale_id_of_product_diagonal)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadNeighborOrdinaryBlock (block)

def dualResidual (s e : PTm n) :=
  iterInv bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
def residualScale (s e : PTm n) :=
  iterModulus bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)

theorem residual_pair (s e : PTm n) :
    let u := halfRank s e
    let B := residual s e
    let D := dualResidual s e
    Γ ⊢[PRAAx] integerCells D u ⋏ same (adjoint B u u) B u u ⋏
      same (rightMap B D u u u) (matScale (naturalPoint (residualScale s e)) (matId u) u u) u u := by
  let E := exponents towerAlpha towerBeta
  let x := pairT s e
  have w : Γ ⊢[PRAAx] iterWidth bases E (num 5) x ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  have a := iter_spec (Γ := Γ) bases E (num 5) x (bases_guard _ _)
  have b := (self_adjoint_iter (Γ := Γ) bases E (num 5) x).andE₁
  have t := a.andE₂.andE₂.andE₂
  exact .andI (integer_resize w t.andE₁) (.andI (self_adjoint_congr_dim w b)
    (rightMap_scale_id_congr (.eqRefl _) w (rightMap_scale_id_of_product_diagonal t.andE₂.andE₂)))

def partialFrame (s e p k : PTm n) := partialChart
  (frame (shear p (modulus s e)) (invRoot p (modulus s e))) (dualResidual s e) (halfRank s e) k

theorem partial_frame (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := partialFrame s e p k
    Γ ⊢[PRAAx] integerCells U (width s e) ⋏ model p one k (gram s e U) (width s e) := by
  have t := residual_pair (Γ := Γ) s e
  have b := tower_data s e hp
  let X := shear p (modulus s e)
  let W := invRoot p (modulus s e)
  have h := unimodular_columns hp (tower_room s e hp a).andE₁ a
  exact .andI (partial_integer hk (four_integer _ _ _ _) t.andE₁)
    (partial_support hp hk b.andE₁ b.andE₂.andE₂ (matIntegral_of_integerCells hp t.andE₁)
      t.andE₂.andE₁ (point_naturalPoint _) t.andE₂.andE₂
      (qDivisible_congr _ _ (binary_norm lo (four00 X (X*W+one) one W)
        (four10 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₁))
      (qDivisible_congr _ _ (binary_norm hi (four01 X (X*W+one) one W)
        (four11 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₂)))

theorem partial_neighbor (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := partialFrame s e p k
    let N := width s e
    let G' := neighbor s e U p k
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p one (matSub G' (gram s e U) N N) N N := by
  have t := partial_frame s e hp hk a
  exact model_precision hp t.andE₂ (rightMap_canonical _ _ _ _ _)
    (matIntegral_pull hp (tower_integral s e hp) (matIntegral_of_integerCells hp t.andE₁))

#print axioms residual_pair
#print axioms partial_frame
#print axioms partial_neighbor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
