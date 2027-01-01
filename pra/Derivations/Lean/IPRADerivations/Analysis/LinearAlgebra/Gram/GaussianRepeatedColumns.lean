import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadAdjoint
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! Rectangular block copies of a single reference frame. The rows
are grouped in blocks of height b and the columns in blocks of
width m. A mixed inner product sees only the shared row block. -/

set_option autoImplicit false
set_option maxHeartbeats 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalConjugation (point_zero point_congr)
open GaussianRationalBlockSums (blockBody block_body_at)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalFiniteProduct (offset_at)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b m r i j k t : PTm n}

def part (A b m t i : PTm n) :=
  sel (eqb (quo t b) (quo i m)) (cell A (rem t b) (rem i m)) qzero

def body : PTm 3 :=
  part (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def copies (A b m r : PTm n) := table body (b*r) (m*r) (pairT A (pairT b m))

def data (U H b m r i j : PTm n) :=
  scalarData (adjoint (copies U b m r) (b*r) (m*r)) (copies H b m r) i j

ipra_subst part [sel,subst_cell,subst_qzero]
ipra_subst copies [subst_table]
ipra_subst data [subst_scalarData,subst_adjoint,subst_copies]

theorem read (A b m : PTm n) (ht : Γ ⊢[PRAAx] lt t (b*r)) (hi : Γ ⊢[PRAAx] lt i (m*r)) :
    Γ ⊢[PRAAx] cell (copies A b m r) t i ≐ part A b m t i := by
  refine (table_lookup _ _ _ _ _ _ ht hi).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 body t i (pairT A (pairT b m)) ≐ _
  ipra_eval [body,subst_part]

theorem offset_lt (ht : Γ ⊢[PRAAx] lt t b) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] lt (b*k+t) (b*r) :=
  Foundations.StackedRowBlockIndexing.block_row_index_lt b r k t hk ht

theorem hit (A : PTm n) (ht : Γ ⊢[PRAAx] lt t b) (hk : Γ ⊢[PRAAx] lt k r)
    (hi : Γ ⊢[PRAAx] lt i (m*r)) (e : Γ ⊢[PRAAx] k ≐ quo i m) :
    Γ ⊢[PRAAx] cell (copies A b m r) (b*k+t) i ≐ cell A t (rem i m) := by
  have a := div_mod_unique_at (q := k) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) (.eqRefl _) ht
  exact (read A b m (offset_lt ht hk) hi).eqTrans
    ((sel_one (eqb_of_eq (a.andE₁.eqTrans e))).eqTrans
      (GaussianScalarDeterminantLastRowProduct.cell_congr (.eqRefl _) a.andE₂ (.eqRefl _)))

theorem miss (A : PTm n) (ht : Γ ⊢[PRAAx] lt t b) (hk : Γ ⊢[PRAAx] lt k r)
    (hi : Γ ⊢[PRAAx] lt i (m*r)) (e : Γ ⊢[PRAAx] neg (k ≐ quo i m)) :
    Γ ⊢[PRAAx] cell (copies A b m r) (b*k+t) i ≐ qzero := by
  have a := div_mod_unique_at (q := k) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) (.eqRefl _) ht
  exact (read A b m (offset_lt ht hk) hi).eqTrans
    (sel_zero (eqb_of_ne (by ipra_rw [a.andE₁]; exact e)))

theorem outside (U H b : PTm n) (hk : Γ ⊢[PRAAx] lt k r)
    (hi : Γ ⊢[PRAAx] lt i (m*r)) (hj : Γ ⊢[PRAAx] lt j (m*r))
    (e : Γ ⊢[PRAAx] neg (k ≐ quo i m) ⋎ neg (k ≐ quo j m)) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k (pairT b (data U H b m r i j)) ≐ qzero := by
  refine (block_body_at _ _ _ _).eqTrans (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)
  ipra_enter [ht] with [hk,hi,hj,e] using [subst_data,subst_qzero]
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (adjoint_at _ _ _ _ _ (offset_lt ht hk) hi) (.eqRefl _)).eqTrans ?_))
  ipra_rcases e as a | a with [ht,hk,hi,hj]
  · exact (qmul_congr ((point_congr (miss _ ht hk hi a)).eqTrans point_zero) (.eqRefl _)).eqTrans
      (qmul_zero_left _)
  · exact (qmul_congr (.eqRefl _) (miss _ ht hk hj a)).eqTrans (qmul_zero_right _)

theorem inside (U H b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] lt k r)
    (hi : Γ ⊢[PRAAx] lt i (m*r)) (hj : Γ ⊢[PRAAx] lt j (m*r))
    (a : Γ ⊢[PRAAx] k ≐ quo i m) (d : Γ ⊢[PRAAx] k ≐ quo j m) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k (pairT b (data U H b m r i j)) ≐
      cell (rightMap (adjoint U b m) H m b m) (rem i m) (rem j m) := by
  have l : Γ ⊢[PRAAx] lt (rem i m) m := (div_mod_at (Common.pos_of_one_le hm)).andE₂
  have u : Γ ⊢[PRAAx] lt (rem j m) m := (div_mod_at (Common.pos_of_one_le hm)).andE₂
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ l u).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hk,hi,hj,l,a,d] using [subst_data,subst_scalarData,subst_adjoint]
  have f := (adjoint_at (Syn.shift (copies U b m r)) _ _ _ _ (offset_lt ht hk) hi)
  simp only [Syn.shift,subst_copies] at f
  exact (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (f.eqTrans ((point_congr (hit _ ht hk hi a)).eqTrans
      (adjoint_at _ _ _ _ _ ht l).eqSymm)) (hit _ ht hk hj d)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms inside
#print axioms outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns
