import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTriangle

/-! # Triangle inequality with a common squared bound and natural weights

If the i-th matrix costs at most the i-th weight times a common
length, the cost of the sum is at most the sum of the weights
times that length. Keep every comparison squared and cleared. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (matMul_zero_right)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAlgebra (matEq_trans matMul_congr_right)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open private natCode_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W : PTm 2} {G H m N x y D R i : PTm n}

def termBounds (F W : PTm 2) (G H m N x y D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (multiply (natCode (Syn.shift D)) (hsNormSq (Syn.shift G) (Syn.shift H)
      (inst2 F (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift m)))
      (natCode (pw (inst2 W (var 0) (Syn.shift y)) two*Syn.shift R)))

ipra_subst termBounds [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,subst_natCode,
  subst_hsNormSq]

theorem term_bound (data : Γ ⊢[PRAAx] termBounds F W G H m N x y D R) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (inst2 F i x) m m))
      (natCode (pw (inst2 W i y) two*R)) := by
  ipra_elim data at i with [hi] using [termBounds,subst_rationalLE,subst_multiply,
    subst_natCode,subst_hsNormSq,subst_inst2]

theorem empty_norm (G H m x : PTm n) (F : PTm 2) :
    Γ ⊢[PRAAx] hsNormSq G H (matSum F zero x m) m m ≐ natCode zero :=
  (matTrace_congr_matEq (matEq_trans
    (matMul_congr_right (rectMetricAdjoint G H (matSum F zero x m) m m) m m m (matSum_zero F x m))
    (matMul_zero_right _ _ _ _))).eqTrans ((matTrace_zero _).eqTrans natCode_zero_eq_scalarZero.eqSymm)

theorem weighted_sum
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (data : Γ ⊢[PRAAx] termBounds F W G H m N x y D R) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (matSum F N x m) m m))
      (natCode (pw (ap2 (sumF W) N y) two*R)) := by
  ipra_binduct_upto N using [subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq,subst_matSum]
  · ipra_rw [sum_zero W y] using [subst_rationalLE,subst_natCode]
    refine rationalLE_congr ?_ (.eqRefl _) (reflexive _)
    exact ((multiply_congr (.eqRefl _) (empty_norm G H m x F)).eqTrans
      ((natCode_multiply D zero).eqTrans (natCode_congr (by ipra_pow_eq)))).eqSymm
  · ipra_step [ih,hj] with [gs,gp,hs,hp,data] using [subst_symmetric,subst_positivePivots,
      subst_termBounds,subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq,subst_matSum]
    ipra_rw [sum_succ' W] using [subst_rationalLE,subst_natCode]
    exact rationalLE_congr (multiply_congr (.eqRefl _)
      (hsNormSq_congr_matEq (matSum_succ _ _ _ _)).eqSymm) (.eqRefl _)
      (weighted_triangle gs gp hs hp ih (term_bound data hj))

#print axioms weighted_sum

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
