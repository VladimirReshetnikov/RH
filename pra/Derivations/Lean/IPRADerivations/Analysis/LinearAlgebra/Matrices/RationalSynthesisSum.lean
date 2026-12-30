import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSynthesis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumOperator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding

/-! # The summands of a matrix built from weighted columns

Each column has its own list length. At step t the corresponding
map uses the t-th summand of each column or zero when its list
has ended. This gives a common family of rectangular maps for an
operator estimate without changing the computed column values. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalRowIndependence (transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_at matSumCellBody)
open RationalMatrixAlgebra
open RationalSumZero (zeroTail drop_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E : PTm 2}
  {m s x i j t N : PTm n}

private def pieceBody (h w E : PTm 2) : PTm 3 :=
  let t := fstT (var 2)
  let x := sndT (var 2)
  let i : PTm 3 := var 1
  condVal (isLt t (inst2 h i x))
    (multiply (cell (inst2 w i x) zero t) (cell (inst2 E i x) t (var 0))) scalarZero

def pieces (h w E : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  table (pieceBody h w E) (fstT (var 1)) (fstT z) (pairT (var 0) (sndT z))

def params (m s x : PTm n) := pairT m (pairT s x)
ipra_subst params [subst_pairT]

def lengths (h : PTm 2) (s x N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ le (inst2 h (var 0) (Syn.shift x)) (Syn.shift N))

ipra_subst lengths [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem piece_table (h w E : PTm 2) (t m s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pieces h w E) t (params m s x) ≐
      table (pieceBody h w E) m s (pairT t x) := by
  ipra_eval! [pieces,params,subst_table,subst_pairT]

theorem piece_at (h w E : PTm 2) (t x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] cell (inst2 (pieces h w E) t (params m s x)) j i ≐
      condVal (isLt t (inst2 h i x))
        (multiply (cell (inst2 w i x) zero t) (cell (inst2 E i x) t j)) scalarZero := by
  refine (cell_congr (piece_table _ _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  ipra_table hj hi [pieceBody,subst_condVal,subst_isLt,subst_multiply,subst_cell,subst_inst2,
    subst_scalarZero]

private theorem term_at (F : PTm 2) (t y j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (matSumCellBody F) t (pairT y (pairT j i)) ≐ cell (inst2 F t y) j i := by
  ipra_eval! [matSumCellBody,subst_cell,subst_inst2]

theorem synthesis_sum_at (w E : PTm 2)
    (lens : Γ ⊢[PRAAx] lengths h s x N)
    (hj : Γ ⊢[PRAAx] lt j m) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] cell (synthesis h w E s m x) j i ≐
      cell (matSum (pieces h w E) N (params m s x) (m+s)) j i := by
  have lim : Γ ⊢[PRAAx] le (inst2 h i x) N := by
    ipra_elim lens at i with [hi] using [lengths,subst_inst2]
  have eq := matSum_at (Γ := Γ) (pieces h w E) N (params m s x) (m+s) j i
    (lt_of_lt_of_le hj (le_add_right _ _)) (lt_of_lt_of_le hi (le_add_left _ _))
  let f := matSumCellBody (pieces h w E)
  let y := pairT (params m s x) (pairT j i)
  have tail : Γ ⊢[PRAAx] zeroTail f (inst2 h i x) N y := by
    unfold zeroTail f y
    ipra_enter [_hlt,ht] with [hi,hj] using [subst_inst2,subst_pairT,subst_params,subst_scalarZero]
    exact (term_at _ _ _ _ _).eqTrans ((piece_at h w E _ _ hj hi).eqTrans
      (condVal_zero (isLt_of_le ht)))
  refine (transpose_lookup _ _ _ _ _ hj hi).eqTrans ((combine_at h w E x hi hj).eqTrans ?_)
  refine Prf.eqTrans ?_ (eq.eqTrans (drop_tail f _ N y lim tail)).eqSymm
  refine matMul_cell_eq_sum f y (zero_lt_succ zero) hj ?_
  unfold f y
  ipra_enter [ht] with [hi,hj] using [subst_inst2,subst_pairT,subst_params,subst_cell,subst_multiply]
  exact (term_at _ _ _ _ _).eqTrans ((piece_at h w E _ _ hj hi).eqTrans (condVal_one (isLt_of_lt ht)))

theorem synthesis_sum (w E : PTm 2) (m : PTm n) (lens : Γ ⊢[PRAAx] lengths h s x N) :
    Γ ⊢[PRAAx] matEq (synthesis h w E s m x)
      (matSum (pieces h w E) N (params m s x) (m+s)) m s := by
  unfold matEq matEqRow
  ipra_enter [hj,hi] with [lens] using
    [subst_synthesis,subst_matSum,subst_params,subst_lengths,subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (synthesis_sum_at w E lens hj hi)

#print axioms piece_table
#print axioms piece_at
#print axioms synthesis_sum_at
#print axioms synthesis_sum

end LeanProofs.IPRA.Analysis.RationalRowProducts
