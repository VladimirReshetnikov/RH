import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointSums

/-! # Adjoint pairs of weighted matrix sums

When a permutation pairs two lists by the adjoint law, transport
the coefficients along its inverse. The bilinear identity for the
two sums also holds when the form is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open GaussianRationalPermutationSum (inverse_at)
open RationalCayley (adjoints subst_adjoints scale_adjoints)
open RationalDivision (rationalEq_of_eq)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (transpose_sum transposeBody_at sum_transport permutedFactors)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V p q : PTm 2} {N G m x y z : PTm n}

def adjointList (U V p : PTm 2) (N G m x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    adjoints (Syn.shift G) (inst2 U (var 0) (Syn.shift x))
      (inst2 V (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)) (Syn.shift m))

ipra_subst adjointList [Syn.shift_subst,Syn.subst_shift,subst_adjoints,subst_inst2]

theorem adjoints_sum (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] adjointList U V p N G m x y z) :
    Γ ⊢[PRAAx] adjoints G (matSum U N x m) (matSum V N y m) m := by
  refine matEq_trans (matMul_congr_left G m m m (transpose_sum _ _ _ _)) (sum_transport perm ?_)
  unfold permutedFactors
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_inst2]
  ipra_rw [transposeBody_at] using [subst_matEq,subst_matMul]
  exact h.allOpen.wk.impE hi

def pullWeights (q c : PTm 2) : PTm 2 :=
  inst2 c (inst2 q (var 0) (fstT (var 1))) (sndT (var 1))

theorem pullWeights_at (q c : PTm 2) (j z w : PTm n) :
    Γ ⊢[PRAAx] inst2 (pullWeights q c) j (pairT z w) ≐ inst2 c (inst2 q j z) w := by
  ipra_eval! [pullWeights,subst_inst2]

theorem adjoints_weighted (c : PTm 2) (w : PTm n)
    (perm : Γ ⊢[PRAAx] permutes p q N z) (h : Γ ⊢[PRAAx] adjointList U V p N G m x y z) :
    Γ ⊢[PRAAx] adjoints G (weighted c U N w x m)
      (weighted (pullWeights q c) V N (pairT z w) y m) m := by
  refine adjoints_sum perm ?_
  unfold adjointList
  ipra_enter [hi] with [perm] using [subst_permutes,subst_adjoints,subst_data,subst_inst2]
  ipra_scope i sh Δ shifting [x,y,z,m,w]
  have back := inverse_at p q _ _ _ perm.andE₂.andE₂.andE₁ hi
  have e := (pullWeights_at (Γ := Δ) q c (inst2 p i z') z' w').eqTrans
    (congrInst2 c back (.eqRefl w'))
  ipra_rw [weighted_at c U w' x' m' i,
    weighted_at (pullWeights q c) V (pairT z' w') y' m' (inst2 p i z')] using [subst_adjoints]
  exact scale_adjoints (rationalEq_of_eq e.eqSymm) (h.allOpen.wk.impE hi)

#print axioms adjoints_sum
#print axioms pullWeights_at
#print axioms adjoints_weighted

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
