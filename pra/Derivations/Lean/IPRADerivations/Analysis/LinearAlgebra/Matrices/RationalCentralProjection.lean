import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationWeights
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankRightTranslation

/-! # Applying the regular kernel to a table of label values

The entry in row s and column ts is c(s⁻¹ts). For central coefficients
its value is c(t). Reindexing by t ↦ ts computes the matrix product
with a table of values read through a label program. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total permutation_at move_lt undo_move
    rightIndex rightIndex_at permutes_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra (matMul matMul_cell_eq_sum)
open RationalPermutationSum (atIndex atIndex_at reindexes reindex_at subst_reindexes sum_eq)
open RationalStarAlgebraTraceForm (matMulSumBody inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G c : PTm 2}
  {q p d f N w x y s t j m : PTm n}

theorem RationalStarAlgebraTraceForm.matMul_cell_sum (A B K : PTm n)
    (hs : Γ ⊢[PRAAx] lt s N) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matMul A B N K m) s j ≐
      sum matMulSumBody K (pairT A (pairT B (pairT s j))) := by
  refine matMul_cell_eq_sum _ _ hs hj ?_
  ipra_enter [_ht] using [subst_pairT,subst_cell,subst_multiply,subst_inst2]
  exact inst2_matMulSumBody _ _ _ _ _

#print axioms RationalStarAlgebraTraceForm.matMul_cell_sum

namespace RationalProjectedEnergy.Regular

def labelBody (F : PTm 2) (W : PTm 3) : PTm 3 :=
  inst3 W (inst2 F (var 0) (fstT (var 2))) (var 1) (sndT (var 2))

def labelTable (F : PTm 2) (W : PTm 3) (N m x a : PTm n) :=
  table (labelBody F W) N m (pairT x a)

ipra_subst labelTable [subst_table,subst_pairT]

def kernelWeight (c : PTm 2) (W : PTm 3) : PTm 3 :=
  multiply (inst2 c (var 0) (fstT (var 2)))
    (inst3 W (var 1) (fstT (sndT (var 2))) (sndT (sndT (var 2))))

theorem label_table_at (F : PTm 2) (W : PTm 3) (x a : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (labelTable F W N m x a) t j ≐ inst3 W (inst2 F t x) j a := by
  ipra_table ht hj [labelBody,subst_inst3,subst_inst2]

theorem kernel_weight_at (c : PTm 2) (W : PTm 3) (t i w j a : PTm n) :
    Γ ⊢[PRAAx] inst3 (kernelWeight c W) t i (pairT w (pairT j a)) ≐
      multiply (inst2 c t w) (inst3 W i j a) := by
  ipra_eval! [kernelWeight,subst_multiply,subst_inst2,subst_inst3]

theorem central_right_cell (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hs : Γ ⊢[PRAAx] lt s (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let u := args q p d f
    let v := inst2 (rightIndex false) t (pairT s u)
    Γ ⊢[PRAAx] rationalEq (cell (centralKernel c (total q p d f) u w) s v) (inst2 c t w) := by
  dsimp only
  have e := central_coefficient hq hp hc ht (move_lt false hq hp ht hs)
  dsimp only at e
  have undo := (permutation_at true q p d f t _).eqTrans (undo_move false hq hp ht hs)
  ipra_rw [undo] at e using [subst_rationalEq,subst_cell]
  ipra_rw [rightIndex_at] using [subst_rationalEq,subst_cell]
  exact e

theorem central_projection_at (W : PTm 3) (a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hs : Γ ⊢[PRAAx] lt s (total q p d f)) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] reindexes F G (rightIndex false) (total q p d f) x y (pairT s (args q p d f))) :
    let N := total q p d f
    let P := centralKernel c N (args q p d f) w
    let A := labelTable F W N m x a
    Γ ⊢[PRAAx] cell (matMul P A N N m) s j ≐
      sum (atIndex (kernelWeight c W) G) N (pairT y (pairT w (pairT j a))) := by
  intro N P A
  have entry := RationalStarAlgebraTraceForm.matMul_cell_sum P A N hs hj
  refine entry.eqTrans (sum_eq (permutes_right hq hp hs) ?_)
  unfold reindexes
  ipra_enter [ht] with [hq,hp,hc,hs,hj,e] using [N,P,A,subst_pairT,subst_inst2,subst_central,
    subst_reindexes,subst_total,subst_args,subst_centralKernel,subst_labelTable]
  have hv := range_at _ _ _ _ (permutes_right hq hp hs).andE₁ ht
  have value := (label_table_at F W (Syn.shift x) (Syn.shift a) hv hj).eqTrans
    (congrInst3 W (reindex_at e ht) (.eqRefl _) (.eqRefl _))
  refine (inst2_matMulSumBody _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (atIndex_at _ _ _ _ _).eqSymm)
  exact (multiply_rationalEq_congr (central_right_cell hq hp hc hs ht)
    (rationalEq_of_eq value)).eqTrans (kernel_weight_at _ _ _ _ _ _ _).eqSymm

#print axioms central_projection_at
#print axioms label_table_at
#print axioms kernel_weight_at
#print axioms central_right_cell

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
