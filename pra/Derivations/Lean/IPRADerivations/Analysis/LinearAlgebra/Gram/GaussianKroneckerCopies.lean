import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerBlocks
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm
import IPRADerivations.Core.Chain

/-! # Multiplying a Gaussian Kronecker matrix by repeated columns

The column at j is supported on block j / s. The first Kronecker
factor therefore contributes just one scalar to the matrix product. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qmul_canonical canonical_congr)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData
  sum_scale_of sum_zero_of_terms zeroTerms)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSingleTerm (sum_single othersZero)
open SpreadNeighborRepeatedColumns (copies subst_copies offset_lt hit miss)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c k s h l j : PTm n}

theorem read_blocks (A B : PTm n) {p t : PTm n}
    (hh : Γ ⊢[PRAAx] lt h a) (hl : Γ ⊢[PRAAx] lt l b)
    (hp : Γ ⊢[PRAAx] lt p c) (ht : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] cell (kron A B a b c k) (b*h+l) (k*p+t) ≐ qmul (cell A h p) (cell B l t) := by
  have d := Foundations.StackedRowBlockIndexing.block_row_div_mod k p t
    (le_trans (Common.one_le_succ _) ht) ht
  refine (read_pair A B hh hl (offset_lt ht hp)).eqTrans ?_
  ipra_rw [d.andE₁,d.andE₂] using [GaussianRationalHorner.subst_qmul,subst_cell]

theorem copies_at (A B Y : PTm n) (hh : Γ ⊢[PRAAx] lt h a)
    (hl : Γ ⊢[PRAAx] lt l b) (hj : Γ ⊢[PRAAx] lt j (s*c)) :
    Γ ⊢[PRAAx] cell (rightMap (kron A B a b c k) (copies Y k s c) (b*a) (k*c) (s*c))
      (b*h+l) j ≐ qmul (cell A h (quo j s)) (cell (rightMap B Y b k s) l (rem j s)) := by
  have hs := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hj)
  have hp := outer hs hj
  let x := scalarData (kron A B a b c k) (copies Y k s c) (b*h+l) j
  have eq : Γ ⊢[PRAAx] inst2 (blockBody scalarBody) (quo j s) (pairT k x) ≐
      qmul (cell A h (quo j s)) (cell (rightMap B Y b k s) l (rem j s)) := by
    refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
      (right_map_cell _ _ _ _ _ _ _ hl (inner j hs)).eqSymm))
    apply sum_scale_of
    ipra_enter [ht] with [hh,hl,hp,hj] using [x,subst_scalarData,subst_kron,subst_copies,subst_cell]
    exact ipra_chain [offset_at _ _ _ _, scalar_body_at _ _ _ _ _,
      qmul_congr (read_blocks _ _ hh hl hp ht) (hit _ ht hp hj (.eqRefl _)),
      qmul_associative _ _ _, qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm]
  refine ipra_chain [right_map_cell _ _ _ _ _ _ _ (offset_lt hl hh) hj,
    sum_blocks scalarBody k c x, sum_single (blockBody scalarBody) c (quo j s) (pairT k x)
      hp ?_ (canonical_congr eq (qmul_canonical _ _)), eq]
  unfold othersZero
  ipra_enter [hu,ne] with [hj] using [x,subst_scalarData,subst_kron,subst_copies]
  refine (block_body_at _ _ _ _).eqTrans (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [ht] with [hj,hu,ne] using [subst_scalarData,subst_kron,subst_copies]
  exact ipra_chain [offset_at _ _ _ _, scalar_body_at _ _ _ _ _,
    qmul_congr (.eqRefl _) (miss _ ht hu hj ne), qmul_zero_right _]

#print axioms read_blocks
#print axioms copies_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
