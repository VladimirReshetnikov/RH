import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralProjection
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifference
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrbit

/-! # Regular kernels preserve label agreement along an orbit

If the two label tables agree under left translation taking l to i,
then the corresponding entries of their images agree. The coefficient
need not be central since (g i)⁻¹(g t) = i⁻¹t. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total permutation permutation_difference
    orbitShift subst_rightDifference rightDifference_lt rightDifference_read)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_congr)
open RationalMatrixAlgebra (matMul)
open RationalPermutationSum (permutes reindexes subst_permutes subst_reindexes reindex_at sum_eq)
open RationalStarAlgebraTraceForm (matMul_cell_sum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2}
  {q p d f x y i j l m t : PTm n}

theorem kernel_orbit_cell (c : PTm 2) (w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hl : Γ ⊢[PRAAx] lt l (total q p d f))
    (ht : Γ ⊢[PRAAx] lt t (total q p d f))
    (hv : Γ ⊢[PRAAx] lt (inst2 (permutation true) t (orbitShift i l (args q p d f)))
      (total q p d f)) :
    let u := args q p d f
    let P := centralKernel c (total q p d f) u w
    Γ ⊢[PRAAx] cell P i (inst2 (permutation true) t (orbitShift i l u)) ≐ cell P l t := by
  intro u P
  refine (centralKernel_at c u w hi hv).eqTrans
    (Prf.eqTrans (congrInst2 c ?_ (.eqRefl w)) (centralKernel_at c u w hl ht).eqSymm)
  exact (congrInst2 _ (.eqRefl _) (Common.congrPairT (rightDifference_read hq hp hi hl).eqSymm
    (.eqRefl u))).eqTrans (permutation_difference true hq hp (rightDifference_lt hq hp hi hl) hl ht)

theorem kernel_orbit (c : PTm 2) (W : PTm 3) (w a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hl : Γ ⊢[PRAAx] lt l (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] permutes (permutation true) (permutation false) (total q p d f)
      (orbitShift i l (args q p d f)) ⋏
      reindexes F G (permutation true) (total q p d f) x y (orbitShift i l (args q p d f))) :
    let N := total q p d f
    let P := centralKernel c N (args q p d f) w
    let A := labelTable F W N m x a
    let B := labelTable G W N m y a
    Γ ⊢[PRAAx] cell (matMul P A N N m) i j ≐ cell (matMul P B N N m) l j := by
  intro N P A B
  refine (matMul_cell_sum P A N hi hj).eqTrans
    (Prf.eqTrans (sum_eq e.andE₁ ?_) (matMul_cell_sum P B N hl hj).eqSymm)
  unfold reindexes
  ipra_enter [ht] with [hq,hp,hi,hl,hj,e] using [N,P,A,B,subst_pairT,subst_inst2,
    subst_reindexes,subst_permutes,subst_total,subst_args,subst_centralKernel,subst_labelTable,
    orbitShift,subst_rightDifference]
  have hv := range_at _ _ _ _ e.andE₁.andE₁ ht
  have value := (label_table_at F W (Syn.shift x) (Syn.shift a) hv hj).eqTrans
    ((congrInst3 W (reindex_at e.andE₂ ht) (.eqRefl _) (.eqRefl _)).eqTrans
      (label_table_at G W (Syn.shift y) (Syn.shift a) ht hj).eqSymm)
  exact (inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((multiply_congr (kernel_orbit_cell c (Syn.shift w) hq hp hi hl ht hv) value).eqTrans
      (inst2_matMulSumBody _ _ _ _ _).eqSymm)

#print axioms kernel_orbit_cell
#print axioms kernel_orbit

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
