import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPackets

/-! The two possible orientations are orthogonal in the binary
identity product. The inverse therefore reduces to the two
separate residual inverse equations. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}
open GaussianRationalSyntheticDivision (qmul_zero_left)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

private theorem selected_inverse (ha : Γ ⊢[PRAAx] lt a two)
    (l : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (r : Γ ⊢[PRAAx] same (rightMap K R u u u) (matId u) u u) :
    Γ ⊢[PRAAx] same (rightMap (select a H K) (select a L R) u u u) (matId u) u u := by
  ipra_cases (lt_two_cases ha) as [z,o] with [l,r]
  · ipra_rw [select_zero _ H K z,select_zero _ L R z] using [subst_same,subst_rightMap]
    exact l
  · ipra_rw [select_one _ H K o,select_one _ L R o] using [subst_same,subst_rightMap]
    exact r

private theorem entry_identity (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hx : Γ ⊢[PRAAx] lt x u) (hy : Γ ⊢[PRAAx] lt y u)
    (l : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (r : Γ ⊢[PRAAx] same (rightMap K R u u u) (matId u) u u) :
    Γ ⊢[PRAAx] qmul (cell (matId two) a b)
      (cell (rightMap (select a H K) (select b L R) u u u) x y) ≐
      cell (matId (two*u)) (u*a+x) (u*b+y) := by
  refine Prf.eqTrans ?_ (isKron_read (tensor_id two u) ha hx hb hy).eqSymm
  ipra_cases (eq_or_ne_nat b a) as [e,g] with [ha,hb,hx,hy,l,r]
  · refine qmul_congr (.eqRefl _) ?_
    ipra_rw [e] using [subst_cell,subst_rightMap,RationalArithmetic.subst_select]
    exact read (selected_inverse ha l r) hx hy
  · have z := (matId_at _ _ _ ha hb).eqTrans (delta_unequal _ _ (.impI (g.wk.impE Prf.hyp0.eqSymm)))
    ipra_rw [z] using [subst_qmul]
    exact (qmul_zero_left _).eqTrans (qmul_zero_left _).eqSymm

theorem chart_inverse (hk : Γ ⊢[PRAAx] le k u)
    (g : Γ ⊢[PRAAx] same (rightMap Y X two two two) (matId two) two two)
    (l : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (r : Γ ⊢[PRAAx] same (rightMap K R u u u) (matId u) u u) :
    let m := two*u
    Γ ⊢[PRAAx] same (rightMap (unchart Y H K u k) (chart X L R u k) m m m) (matId m) m m := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hk,g,l,r] using [subst_same,subst_rightMap,subst_unchart,subst_chart,subst_matId]
  ipra_scope [i,j] sh Δ shifting [X,Y,H,K,L,R]
  have a := unpack hk hi
  have b := unpack hk hj
  have t := tensor_product (packet_kron Y' H' K' hi hk) (packet_kron X' L' R' hj hk)
  have d := isKron_read t a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁
  refine (select_product hi hj (index_lt hk hi) (index_lt hk hj)
    (rear_row _ _ _ hi) (front_col _ _ _ hj)).eqTrans (d.eqTrans ?_)
  exact (qmul_congr (read g a.andE₁ b.andE₁) (.eqRefl _)).eqTrans
    ((entry_identity a.andE₁ b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁ l r).eqTrans
      (identity_index hk hi hj))

#print axioms chart_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
