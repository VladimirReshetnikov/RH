import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialPair

/-! The chart index is injective. A binary Kronecker product
with an identity binary factor only reads the two diagonal choices
of residual matrix, so they alone need inverse equations. -/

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

open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalSyntheticDivision (qmul_zero_left)
open SpreadNeighborOrdinaryBlock (lt_two_cases)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

theorem index_injective (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i (two*u)) (hj : Γ ⊢[PRAAx] lt j (two*u))
    (h : Γ ⊢[PRAAx] index u k i ≐ index u k j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have l := unpack hk hi
  have t := unpack hk hj
  unfold index at h
  have d := euclid_unique h l.andE₂.andE₁ t.andE₂.andE₁
  exact l.andE₂.andE₂.eqSymm.eqTrans ((place_congr u k d.andE₁ d.andE₂).eqTrans t.andE₂.andE₂)

theorem identity_index (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i (two*u)) (hj : Γ ⊢[PRAAx] lt j (two*u)) :
    Γ ⊢[PRAAx] cell (matId (two*u)) (index u k i) (index u k j) ≐ cell (matId (two*u)) i j := by
  refine (matId_at _ _ _ (index_lt hk hi) (index_lt hk hj)).eqTrans
    (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm)
  ipra_cases (eq_or_ne_nat i j) as [e,g] with [hk,hi,hj]
  · ipra_rw [e] using [subst_delta,subst_index]
    exact (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl _)).eqTrans
      (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl _)).eqSymm
  · exact (delta_unequal _ _ (.impI (g.wk.impE (index_injective hk.wk hi.wk hj.wk Prf.hyp0)))).eqTrans
      (delta_unequal _ _ g).eqSymm

theorem residual_inverse (ha : Γ ⊢[PRAAx] lt a two)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matId u) u u) :
    Γ ⊢[PRAAx] same (rightMap (basisAt B u a) (basisAt D u a) u u u) (matId u) u u := by
  unfold basisAt
  ipra_cases (lt_two_cases ha) as [z,o] with [h]
  · ipra_rw [select_zero _ _ B z,select_zero _ _ D z] using [subst_same,subst_rightMap]
    exact rightMap_id_left _ _ _ (matId_canonical _)
  · ipra_rw [select_one _ _ B o,select_one _ _ D o] using [subst_same,subst_rightMap]
    exact h

theorem tensor_identity_entry (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hx : Γ ⊢[PRAAx] lt x u) (hy : Γ ⊢[PRAAx] lt y u)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matId u) u u) :
    Γ ⊢[PRAAx] qmul (cell (matId two) a b)
      (cell (rightMap (basisAt B u a) (basisAt D u b) u u u) x y) ≐
      cell (matId (two*u)) (u*a+x) (u*b+y) := by
  refine Prf.eqTrans ?_ (isKron_read (tensor_id two u) ha hx hb hy).eqSymm
  ipra_cases (eq_or_ne_nat b a) as [e,g] with [ha,hb,hx,hy,h]
  · refine qmul_congr (.eqRefl _) ?_
    ipra_rw [e] using [subst_cell,subst_rightMap,subst_basisAt]
    exact read (residual_inverse ha h) hx hy
  · have z := (matId_at _ _ _ ha hb).eqTrans (delta_unequal _ _ (.impI (g.wk.impE Prf.hyp0.eqSymm)))
    ipra_rw [z] using [subst_qmul]
    exact (qmul_zero_left _).eqTrans (qmul_zero_left _).eqSymm

#print axioms index_injective
#print axioms identity_index
#print axioms residual_inverse
#print axioms tensor_identity_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
