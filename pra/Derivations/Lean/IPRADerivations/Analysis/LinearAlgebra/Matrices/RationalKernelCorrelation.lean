import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRightKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation

/-! # Correlations on the columns of a right invariant kernel

Translating both indices conjugates their right difference.
In each fixed column the differences enumerate all ranks once,
so the trace pairing contributes one copy of the same dot product
per column. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks conjugation
   rightDifference rightDifference_translate relativeIndex restoreIndex permutes_relative)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalPermutationSum (range_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_refl
  multiply_rationalEq_congr rationalEq_symm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (constantDiagonal trace_constant matTrace)
open RationalPermutationMatrix (matrix subst_matrix mul_at mul_right_at transpose_inverse)
open RationalPermutationSum (permutes byValue sum_by_value)
open RationalSignedPairing (dot moved dot_at moved_at subst_dot)
open RationalStarAlgebraTraceForm (matMulSumBody matMul_cell_eq_ratSum inst2_matMulSumBody)
open RationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g N i j z u : PTm n} {c : PTm 2}

def translateKernel (K N u g : PTm n) :=
  let U := matrix (permutation true) N (pairT g u)
  matMul (matMul U K N N N) (transpose U N N) N N N

ipra_subst translateKernel [subst_matMul,subst_transpose,subst_matrix]

theorem translated_entry (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let K := rightKernel c N u z
    Γ ⊢[PRAAx] rationalEq (cell (translateKernel K N u g) i j)
      (inst2 c (inst2 conjugation (rightDifference i j u) (pairT g u)) z) := by
  intro N u K
  have h := permutes_ranks hq hp hg
  have a : Γ ⊢[PRAAx] permutes (permutation true) (permutation false) N (pairT g u) :=
    .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))
  have r := a.andE₁
  have x := range_at _ _ _ _ r hi
  have y := range_at _ _ _ _ r hj
  refine rationalEq_trans (matEq_at (matMul_congr_right _ _ _ _ (transpose_inverse a)) hi hj) ?_
  refine rationalEq_trans (mul_right_at _ h hi hj) (rationalEq_trans (mul_at _ r hi y) ?_)
  exact rationalEq_of_eq ((rightKernel_at _ _ _ x y).eqTrans
    (congrInst2 _ (rightDifference_translate hq hp hg hi hj) (.eqRefl _)))

theorem column_correlation (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let K := rightKernel c N u z
    let V := translateKernel K N u g
    Γ ⊢[PRAAx] rationalEq (cell (matMul (transpose K N N) V N N N) j j)
      (dot c (moved conjugation c) N z (pairT (pairT g u) z)) := by
  intro N u K V
  have h := permutes_relative hq hp hj
  have perm : Γ ⊢[PRAAx] permutes restoreIndex relativeIndex N (pairT j u) :=
    .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hj hj) ?_
  apply rationalEq_symm
  apply rationalEq_of_eq
  apply sum_by_value perm
  dsimp only [byValue,V,K,u,N]
  ipra_enter [hi] with [hq,hp,hg,hj] using [subst_total,subst_args,subst_inst2,subst_rationalEq,
    subst_rightKernel,subst_translateKernel,subst_transpose]
  ipra_scope i sh Δ shifting [q,p,d,f,z,g,j]
  let t := args q' p' d' f'
  let l := rightDifference i j' t
  let m := total q' p' d' f'
  let A := rightKernel c m t z'
  have x := rightKernel_at c t z' hi hj
  have v := translated_entry c z' hq hp hg hi hj
  have v' := rationalEq_trans v (rationalEq_of_eq (moved_at conjugation c l (pairT g' t) z').eqSymm)
  have mul := multiply_rationalEq_congr (rationalEq_of_eq
    ((transpose_lookup _ _ _ _ _ hj hi).eqTrans x)) v'
  exact rationalEq_of_eq ((dot_at c (moved conjugation c) z' (pairT (pairT g' t) z') l).eqTrans
    (mul.eqSymm.eqTrans (inst2_matMulSumBody (transpose A m m)
      (translateKernel A m t g') j' j' i).eqSymm))

theorem kernel_correlation (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let K := rightKernel c N u z
    let V := translateKernel K N u g
    Γ ⊢[PRAAx] matTrace (matMul (transpose K N N) V N N N) N ≐
      multiply (natCode N) (dot c (moved conjugation c) N z (pairT (pairT g u) z)) := by
  dsimp only
  apply trace_constant
  unfold constantDiagonal
  ipra_enter [hj] with [hq,hp,hg] using [subst_total,subst_args,subst_rationalEq,
    subst_cell,subst_matMul,subst_transpose,subst_translateKernel,subst_rightKernel,subst_dot]
  exact column_correlation c _ hq hp hg hj

#print axioms translated_entry
#print axioms column_correlation
#print axioms kernel_correlation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
