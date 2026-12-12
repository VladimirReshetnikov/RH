import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassIncidenceSteps

/-! Apply both telescoping identities to literal Gaussian finite
sums in the Gram matrix. The two induction indices are independent
of the fixed p by p grid. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborKronecker (term data subst_data)
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums (scalarBody)
open GaussianRationalRightMapRank (right_map_cell)

def arg (m i j : PTm n) := data (incidence m) (succ m*succ m) m i j

ipra_subst arg [subst_data,subst_incidence]

def rowData (m k i j : PTm n) := pairT (succ m*k) (arg m i j)
def blockData (m i j : PTm n) := pairT (succ m) (arg m i j)

ipra_subst rowData [subst_arg]
ipra_subst blockData [subst_arg]

theorem edge_at (hk : Γ ⊢[PRAAx] lt k (succ m)) (ht : Γ ⊢[PRAAx] lt t (succ m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 scalarBody (succ m*k+t) (arg m i j) ≐
      qmul (point (edge k t i)) (edge k t j) :=
  (term _ (offset_lt ht hk) hi _).eqTrans
    (qmul_congr (point_congr (incidence_at hk ht hi)) (incidence_at hk ht hj))

theorem grouped (hk : Γ ⊢[PRAAx] lt k (succ m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k (pairT (succ m) (arg m i j)) ≐ subtotal k k i j := by
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (panel_full _ _ (le_of_lt hk)))
  change Γ ⊢[PRAAx] sum (offB scalarBody) (succ m) (rowData m k i j) ≐ panel k (succ m) i j
  ipra_binduct_upto (succ m) using [subst_sum,subst_panel,subst_rowData]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (panel_zero _ _ _).eqSymm
  · ipra_step [ih,ht] with [hk,hi,hj] using [subst_sum,subst_panel,subst_rowData]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ((qadd_congr ih
      ((offset_at _ _ _ _).eqTrans (edge_at hk ht hi hj))).eqTrans (panel_step _ _ _ _))

theorem incidence_gram (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (gram (incidence m) (succ m*succ m) m) i j ≐ potential (succ m) i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((sum_blocks scalarBody _ _ _).eqTrans ?_)
  change Γ ⊢[PRAAx] sum (blockBody scalarBody) (succ m) (blockData m i j) ≐ _
  ipra_binduct_upto (succ m) using [subst_sum,subst_potential,subst_blockData]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (initial _ _).eqSymm
  · ipra_step [ih,hk] with [hi,hj] using [subst_sum,subst_potential,subst_blockData]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (grouped hk hi hj)).eqTrans (advance _ _ _))

#print axioms incidence_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
