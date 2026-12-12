import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassKronecker

/-! Blockwise contraction of a rectangular tensor frame. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (multiplyBody sum_multiply multiply_body_at)
open GaussianRationalRightMapRank (right_map_cell)

def data (A a m i j : PTm n) := scalarData (adjoint A a m) A i j
ipra_subst data [subst_scalarData,subst_adjoint]

theorem term (A : PTm n) (hk : Γ ⊢[PRAAx] lt k a) (hi : Γ ⊢[PRAAx] lt i m) (j : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody k (data A a m i j) ≐ qmul (point (cell A k i)) (cell A k j) :=
  (scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (adjoint_at _ _ _ _ _ hk hi) (.eqRefl _))

theorem pair_term (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] lt k a)
    (ht : Γ ⊢[PRAAx] lt t b) (hi : Γ ⊢[PRAAx] lt i (p*m)) (hj : Γ ⊢[PRAAx] lt j (p*m)) :
    Γ ⊢[PRAAx] inst2 scalarBody (b*k+t)
      (data (kron A B a b m p) (b*a) (p*m) i j) ≐
      qmul (inst2 scalarBody k (data A a m (quo i p) (quo j p)))
        (inst2 scalarBody t (data B b p (rem i p) (rem j p))) := by
  refine (term _ (offset_lt ht hk) hi _).eqTrans ?_
  exact (qmul_congr (point_congr (read_pair _ _ hk ht hi)) (read_pair _ _ hk ht hj)).eqTrans
    ((exchange _ _ _ _).eqTrans (qmul_congr (term _ hk (outer hp hi) _).eqSymm
      (term _ ht (inner _ hp) _).eqSymm))

theorem grouped (A B b : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] lt k a)
    (hi : Γ ⊢[PRAAx] lt i (p*m)) (hj : Γ ⊢[PRAAx] lt j (p*m)) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k (pairT b (data (kron A B a b m p) (b*a) (p*m) i j)) ≐
      qmul (inst2 scalarBody k (data A a m (quo i p) (quo j p))) (cell (gram B b p) (rem i p) (rem j p)) := by
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (right_map_cell _ _ _ _ _ _ _ (inner i hp) (inner j hp)).eqSymm))
  refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hp,hk,hi,hj] using [subst_data,subst_kron,subst_scalarData,subst_adjoint]
  exact (offset_at _ _ _ _).eqTrans ((pair_term _ _ hp hk ht hi hj).eqTrans (multiply_body_at _ _ _ _).eqSymm)

#print axioms grouped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
