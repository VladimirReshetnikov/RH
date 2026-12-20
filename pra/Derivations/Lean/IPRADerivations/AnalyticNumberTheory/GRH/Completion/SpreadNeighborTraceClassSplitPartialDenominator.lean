import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTower

/-! Only the conductor is needed as a denominator for the
inverse packet. The progression prime cannot divide it. -/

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
open SpreadCodedCyclotomicGramInverse (tower_modulus_eq tower_coprime_of_room)
open SpreadCodedTowerHenselSeed
  (self_adjoint_congr_dim self_adjoint_iter matIntegral_congr_dim matIntegral_of_integerCells
   point_naturalPoint rightMap_scale_id_congr rightMap_scale_id_of_product_diagonal)
open SpreadNeighborOrdinaryBlock (block)
open GaussianRationalHorner (ofGaussian subst_ofGaussian)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open private matIntegral_matScale_inv from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerHenselSeed

theorem residual_unit (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] le one (residualScale s e) ⋏ neg (dvd p (residualScale s e)) := by
  have room := tower_room s e hp a
  have h := tower_modulus_eq (Γ := Γ) s e
  have hn := (tower_coprime_of_room s e p hp room.andE₂).andE₁
  refine .andI (le_congr (.eqRefl one) h.eqSymm room.andE₁) (.impI (hn.wk.impE ?_))
  exact dvd_congr (d := p) h.wk Prf.hyp0

def divideForm (B q u : PTm n) := matScale (ofGaussian oneCode q) B u u

theorem divide_local (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (c : Γ ⊢[PRAAx] neg (dvd p q))
    (b : Γ ⊢[PRAAx] matIntegral p B u u) :
    Γ ⊢[PRAAx] matIntegral p (divideForm B q u) u u := by
  have h := matIntegral_matScale_inv hp hq c b
  have e : Γ ⊢[PRAAx] q * pw p zero ≐ q := by
    ipra_rw [pw_zero]
    ipra_ring
  ipra_rw [e] at h using [subst_matScale,subst_matIntegral,subst_ofGaussian]
  exact h

theorem divide_product (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matScale (naturalPoint q) (matId u) u u) u u) :
    Γ ⊢[PRAAx] same (rightMap (divideForm B q u) D u u u) (matId u) u u := by
  let c := ofGaussian oneCode q
  have e := (qmul_commutative c (naturalPoint q)).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hq)
  exact chain (rightMap_scale_left c B D u u u) (chain (matScale_congr (.eqRefl _) h)
    (chain (matScale_mul _ _ _ _ _)
      (chain (matScale_congr e (same_refl _ _ _)) (matScale_one _ _ _ (matId_canonical _)))))

#print axioms residual_unit
#print axioms divide_local
#print axioms divide_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
