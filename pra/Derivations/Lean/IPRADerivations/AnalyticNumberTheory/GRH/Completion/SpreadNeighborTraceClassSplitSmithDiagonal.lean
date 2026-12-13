import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAction

/-! In the paired bases each off-diagonal entry vanishes. The
exceptional index may be any valid index, including the only index
of the block for p = 2. -/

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

open GaussianRationalMetric (qnegative)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

def apartRow (A u i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift u) ⟶ neg (Syn.shift i ≐ var 0) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ qzero)

def diagonalOnly (A u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift u) ⟶ apartRow (Syn.shift A) (Syn.shift u) (var 0))

ipra_subst apartRow [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst diagonalOnly [Syn.subst_shift,Syn.shift_subst,subst_apartRow]

theorem diagonal_at (h : Γ ⊢[PRAAx] diagonalOnly A u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell A i j ≐ qzero := by
  unfold diagonalOnly at h
  ipra_specialize h at i as a with [hi] using [subst_apartRow]
  unfold apartRow at a
  ipra_specialize a at j as b with [hj,ne] using [subst_cell]
  exact b

private theorem pivot {x c : PTm n} (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] qadd (qmul x c) (qmul (qadd (qmul x qone) (qnegative qone)) (qsub qzero c)) ≐ c := by
  ipra_gauss_eq with [hc]

private theorem simplify (x d b c : PTm n) :
    Γ ⊢[PRAAx] qsub
      (qadd (qmul x d) (qmul (qadd (qmul x b) (qnegative qone)) (qsub qzero c)))
      (qmul c (qsub qone b)) ≐ qadd (qmul x d) (qmul (qsub qone x) (qmul b c)) := by
  ipra_gauss_eq

theorem prime_entry (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t (pred p))
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    let m := pred p
    Γ ⊢[PRAAx] cell (pairFrame (primeBlock p) (left m t) (right p t) m) i j ≐
      qadd (qmul (naturalPoint p) (delta i j))
        (qmul (qsub qone (naturalPoint p)) (qmul (delta t i) (delta t j))) := by
  let m := pred p
  refine (left_action (rightMap_canonical (primeBlock p) (right p t) m m m) ht hi hj).eqTrans ?_
  refine (qsub_congr (right_action hp ht hi hj)
    (qmul_congr (right_action hp ht ht hj) (.eqRefl _))).eqTrans ?_
  have a := delta_equal (Γ := Γ) t t (.eqRefl _)
  have b := delta_symm_eq (Γ := Γ) i t
  have e := qmul_congr (.eqRefl (naturalPoint p)) a
  have f := qmul_congr (.eqRefl (naturalPoint p)) b
  refine Prf.eqTrans ?_ (simplify (naturalPoint p) (delta i j) (delta t i) (delta t j))
  refine qsub_congr (qadd_congr (.eqRefl _) (qmul_congr (qadd_congr f (.eqRefl _)) (.eqRefl _)))
    (qmul_congr ?_ (.eqRefl _))
  refine Prf.eqTrans ?_ (pivot (x := naturalPoint p) (delta_canonical t j))
  exact qadd_congr (.eqRefl _) (qmul_congr (qadd_congr e (.eqRefl _)) (.eqRefl _))

private theorem diff (t : PTm n) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] qmul (delta t i) (delta t j) ≐ qzero := by
  ipra_cases (eq_or_ne_nat t i) as [a,b] with [ne]
  · ipra_rw [a,delta_unequal _ _ ne] using [subst_delta,subst_qmul]
    exact qmul_zero_right _
  · ipra_rw [delta_unequal _ _ b] using [subst_qmul]
    exact qmul_zero_left _

theorem prime_diagonal (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t (pred p)) :
    let m := pred p
    Γ ⊢[PRAAx] diagonalOnly (pairFrame (primeBlock p) (left m t) (right p t) m) m := by
  unfold diagonalOnly apartRow
  ipra_enter [hi,hj,ne] with [hp,ht] using
    [subst_pairFrame,subst_primeBlock,subst_left,subst_right,subst_cell]
  ipra_scope [a,b] sh Δ shifting [t]
  refine (prime_entry hp ht hi hj).eqTrans ?_
  ipra_rw [delta_unequal _ _ ne,diff t' ne] using [subst_qmul,subst_qadd]
  ipra_gauss_eq

#print axioms diagonal_at
#print axioms prime_entry
#print axioms prime_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
