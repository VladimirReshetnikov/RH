import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedTable
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadGaussianFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCovariance

/-! Read the exact Gaussian matrix product of two translates from
the signed Gram sums in the covariance test. The left translate is
conjugated. The reference indexing stores the right column first. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (represents represents_congr qmul_represents)
open GaussianRationalConjugation (point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (equal_of_values equal_refl re_mul im_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open SpreadGramEntries (Coordinates channel dotCell product atIndex subst_dotCell)
open SpreadGramExchange (row_entry row_sum)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open LeanProofs.IPRA.Analysis.SpreadGaussianFold (accumulate sums)
open SpreadGramCovariance (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productAt (Y Z L d i j : PTm n) := cell (rightMap (adjoint Y L d) Z d L d) i j

def index (G d g i h j : PTm n) := (g*d+i)*(G*d)+(h*d+j)

ipra_subst productAt [GaussianPolynomialDeterminantTerms.subst_cell,GaussianRationalRightMapRank.subst_rightMap]
ipra_subst index

def packed (X : Coordinates) (u y : PTm n) :=
  code ((channel X true false).rows.val u y) ((channel X true true).rows.val u y)

theorem term_at (X : Coordinates) (imag : Bool) (N i j t x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j N) :
    ZT.toZ Γ ((SpreadGramExchange.row (channel X true imag)).val t (pairT (i*N+j) (pairT N x))) =
      ZT.toZ Γ (dotCell X true imag j i t x) := by
  have p := BlockSum.qr_block (i := i) (Common.pos_of_one_le hN) hj
  rw [row_entry,SpreadGramEntries.channel_at]
  apply ZT.toZ_eq
  ipra_rw [p.andE₂,p.andE₁] using [ZT.subst_eq,subst_dotCell]
  exact ZT.derive rfl

theorem term (X : Coordinates) (Y Z L d g h x R i j t N : PTm n)
    (hY : Γ ⊢[PRAAx] clears X Y L d g x R) (hZ : Γ ⊢[PRAAx] clears X Z L d h x R)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (ht : Γ ⊢[PRAAx] lt t L) (hN : Γ ⊢[PRAAx] le one N)
    (hcol : Γ ⊢[PRAAx] lt (h*d+j) N) :
    let y := pairT ((g*d+i)*N+(h*d+j)) (pairT N x)
    Γ ⊢[PRAAx] represents (inst2 scalarBody t (scalarData (adjoint Y L d) Z i j))
      (code ((SpreadGramExchange.row (channel X true false)).val t y)
        ((SpreadGramExchange.row (channel X true true)).val t y)) (R*R) := by
  intro y
  have left := point_represents _ _ _ hR (at_cell _ _ _ _ _ _ _ _ _ hY ht hi)
  have right := at_cell _ _ _ _ _ _ _ _ _ hZ ht hj
  have eq := (scalar_body_at (adjoint Y L d) Z i j t).eqTrans
    (qmul_congr (adjoint_at Y L d t i ht hi) (.eqRefl _))
  refine represents_congr eq.eqSymm ?_ (.eqRefl _)
    (qmul_represents _ _ _ _ _ _ hR hR left right)
  apply equal_of_values <;>
    simp only [y,re_mul,im_mul,re_conjugate,im_conjugate,eval_re_code,eval_im_code,
      term_at X _ N (g*d+i) (h*d+j) t x hN hcol,dotCell,product,atIndex,
      Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul] <;> ring

theorem gram_at (X : Coordinates) (Y Z L G d g h x R i j : PTm n)
    (hY : Γ ⊢[PRAAx] clears X Y L d g x R) (hZ : Γ ⊢[PRAAx] clears X Z L d h x R)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] represents (productAt Y Z L d i j)
      (packed X (index G d g i h j) (data G d L x)) (R*R) := by
  have hN : Γ ⊢[PRAAx] le one (G*d) := Common.one_le_mul _ _
    (le_trans (Common.one_le_succ h) hh) (le_trans (Common.one_le_succ j) hj)
  have hcol : Γ ⊢[PRAAx] lt (h*d+j) (G*d) := by
    refine le_trans ?_ (mul_le_mul_right d hh)
    refine le_congr ?_ ?_ (add_le_add_left (h*d) hj) <;> ipra_ring
  let y := pairT (index G d g i h j) (pairT (G*d) x)
  refine represents_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_ (.eqRefl _)
    (accumulate scalarBody (SpreadGramExchange.row (channel X true false))
      (SpreadGramExchange.row (channel X true true)) L y y _ _ (Common.one_le_mul _ _ hR hR) ?_)
  · apply equal_of_values <;>
      simp only [packed,sums,data,y,eval_re_code,eval_im_code,row_sum]
  · ipra_enter [ht] with [hY,hZ,hR,hi,hj,hN,hcol] using [y,index,subst_clears,subst_scalarData,subst_adjoint]
    exact term X _ _ _ _ _ _ _ _ _ _ _ _ hY hZ hR hi hj ht hN hcol

#print axioms gram_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable
