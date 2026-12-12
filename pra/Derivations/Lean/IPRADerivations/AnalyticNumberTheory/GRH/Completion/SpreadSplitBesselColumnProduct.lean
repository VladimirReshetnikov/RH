import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselColumnSupport

/-! Read a matrix product with a supported column by summing
only over its one active block. The width may vary independently
of the number of blocks and the outside dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical subst_sum)
open GaussianRationalBlockSums (sum_blocks block_body_at blockBody)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalarBody scalar_body_at
  deltaBody delta_body_at sum_delta)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stripDot (A B L i j c : PTm n) :=
  sum (offB scalarBody) L (pairT (L*c) (scalarData A B i j))
ipra_subst stripDot

theorem mask_strip (A B C L i j c a : PTm n)
    (h : Γ ⊢[PRAAx] supported B C L j c) (ha : Γ ⊢[PRAAx] lt a C) :
    let v := stripDot A B L i j a
    Γ ⊢[PRAAx] v ≐ qmul (GaussianRationalFiberVandermonde.delta c a) v := by
  dsimp only
  unfold stripDot
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,ha] using [subst_supported,subst_scalarData,
    GaussianRationalFiberVandermonde.subst_delta]
  exact (mask_term (Syn.shift A) _ _ _ (Syn.shift i) _ _ _ _ h ha hk).eqTrans
    (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqSymm

theorem short_dot (A B C L i j c : PTm n)
    (h : Γ ⊢[PRAAx] supported B C L j c) (hc : Γ ⊢[PRAAx] lt c C) :
    Γ ⊢[PRAAx] scalarDot A B (C*L) i j ≐ stripDot A B L i j c := by
  let x := scalarData A B i j
  have r := block_body_at (Γ := Γ) scalarBody L c x
  refine (sum_index_congr scalarBody (mul_comm C L) (.eqRefl x)).eqTrans
    ((sum_blocks _ _ _ _).eqTrans (Prf.eqTrans ?_
      ((GaussianRationalMatrixFiniteSums.sum_delta (blockBody scalarBody) C c (pairT L x) hc).eqTrans
        ((recode_congr r).eqTrans (recode_eq _ (sum_canonical _ _ _))))))
  refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody scalarBody)
    (GaussianRationalMatrixFiniteSums.deltaBody (blockBody scalarBody)) C (pairT L x) (pairT c (pairT L x)) ?_
  dsimp only [x]
  ipra_enter [ha] with [h] using [subst_supported,subst_scalarData]
  exact (block_body_at _ _ _ _).eqTrans ((mask_strip _ _ _ _ _ _ _ _ h ha).eqTrans
    ((qmul_congr (.eqRefl _) (block_body_at _ _ _ _).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

theorem short_product (A B M C L N i j c : PTm n)
    (h : Γ ⊢[PRAAx] supported B C L j c) (hc : Γ ⊢[PRAAx] lt c C)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap A B M (C*L) N) i j ≐ stripDot A B L i j c :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (short_dot A B C L i j c h hc)

#print axioms short_dot
#print axioms short_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
