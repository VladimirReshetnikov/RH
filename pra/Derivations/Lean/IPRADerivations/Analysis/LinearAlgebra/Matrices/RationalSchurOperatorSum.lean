import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOperatorSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurTriangle

/-! # Finite Schur estimate for matrices

Each summand has squared norm controlled by the product of a forward
weight and a reverse weight. Sum the two families separately before
multiplying. Neither weight has to be nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive)
open RationalArithmetic (multiply subst_multiply)
open RationalGreedySubspaceSelection (matSum matSum_succ subst_matSum)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W V : PTm 2} {G H m N x y z D R i : PTm n}

def schurBounds (F W V : PTm 2) (G H m N x y z D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (multiply (natCode (Syn.shift D)) (hsNormSq (Syn.shift G) (Syn.shift H)
      (inst2 F (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift m)))
      (natCode (inst2 W (var 0) (Syn.shift y)*inst2 V (var 0) (Syn.shift z)*Syn.shift R)))

ipra_subst schurBounds [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,subst_natCode,
  subst_hsNormSq]

theorem schur_term (data : Γ ⊢[PRAAx] schurBounds F W V G H m N x y z D R) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (inst2 F i x) m m))
      (natCode (inst2 W i y*inst2 V i z*R)) := by
  ipra_elim data at i with [hi] using [schurBounds,subst_rationalLE,subst_multiply,
    subst_natCode,subst_hsNormSq,subst_inst2]

theorem schur_sum
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (data : Γ ⊢[PRAAx] schurBounds F W V G H m N x y z D R) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (matSum F N x m) m m))
      (natCode (ap2 (sumF W) N y*ap2 (sumF V) N z*R)) := by
  ipra_binduct_upto N using [subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq,subst_matSum]
  · ipra_rw [sum_zero W y,sum_zero V z] using [subst_rationalLE,subst_natCode]
    refine rationalLE_congr ?_ (.eqRefl _) (reflexive _)
    exact ((multiply_congr (.eqRefl _) (empty_norm G H m x F)).eqTrans
      ((natCode_multiply D zero).eqTrans (natCode_congr (by ipra_ring)))).eqSymm
  · ipra_step [ih,hj] with [gs,gp,hs,hp,data] using [subst_symmetric,subst_positivePivots,
      subst_schurBounds,subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq,subst_matSum]
    ipra_rw [sum_succ' W,sum_succ' V] using [subst_rationalLE,subst_natCode]
    exact rationalLE_congr (multiply_congr (.eqRefl _)
      (hsNormSq_congr_matEq (matSum_succ _ _ _ _)).eqSymm) (.eqRefl _)
      (schur_triangle gs gp hs hp ih (schur_term data hj))

#print axioms schur_sum

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
