import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Comparing weighted matrix traces on two spaces

Pair each matrix family with an arbitrary square matrix on its own
space. Equality of these pairings on the list implies equality on every
common rational linear combination. For projectors the input values
are the characters on the corresponding summands. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (matMul_zero_left)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_add_congr multiply_rationalEq_congr)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_add matTrace_congr_matEq
  matTrace_zero matTrace_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2} {P Q m b N x y i : PTm n}

def characters (U V : PTm 2) (N P Q m b x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (matTrace (matMul (inst2 U (var 0) (Syn.shift x)) (Syn.shift P)
      (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m))
      (matTrace (matMul (inst2 V (var 0) (Syn.shift y)) (Syn.shift Q)
        (Syn.shift b) (Syn.shift b) (Syn.shift b)) (Syn.shift b)))
ipra_subst characters [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_matTrace,
  subst_matMul,subst_inst2]

theorem character_at (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (inst2 U i x) P m m m) m)
      (matTrace (matMul (inst2 V i y) Q b b b) b) := by
  ipra_elim h at i with [hi] using [characters,subst_rationalEq,subst_matTrace,subst_matMul,subst_inst2]

private theorem empty_trace (c F : PTm 2) (P z x m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (weighted c F zero z x m) P m m m) m ≐
      RationalGaussianEmbedding.scalarZero :=
  (matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ (matSum_zero _ _ _))
    (matMul_zero_left _ _ _ _))).eqTrans (matTrace_zero _)

private theorem trace_step (c F : PTm 2) (P i z x m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (weighted c F (succ i) z x m) P m m m) m ≐
      RationalArithmetic.add (matTrace (matMul (weighted c F i z x m) P m m m) m)
        (RationalArithmetic.multiply (inst2 c i z) (matTrace (matMul (inst2 F i x) P m m m) m)) := by
  refine (matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ (matSum_succ _ _ _ _))
    (matMul_add_left _ _ _ _ _ _))).eqTrans ((matTrace_add _ _ _).eqTrans
      (RationalAlgebra.add_congr (.eqRefl _) ?_))
  ipra_rw [weighted_at] using [subst_matTrace,subst_matMul]
  exact (matTrace_congr_matEq (scaleMat_mul_right _ _ _ _ _ _)).eqTrans (matTrace_scale _ _ _)

theorem weighted_characters (c : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] characters U V N P Q m b x y) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (weighted c U N z x m) P m m m) m)
      (matTrace (matMul (weighted c V N z y b) Q b b b) b) := by
  ipra_induct_upto N using [subst_rationalEq,subst_matTrace,subst_matMul,subst_weighted]
  · exact rationalEq_of_eq ((empty_trace _ _ _ _ _ _).eqTrans (empty_trace _ _ _ _ _ _).eqSymm)
  · ipra_step [ih,hi] with [h] using
      [subst_rationalEq,subst_matTrace,subst_matMul,subst_weighted,subst_characters]
    exact rationalEq_congr (trace_step _ _ _ _ _ _ _).eqSymm (trace_step _ _ _ _ _ _ _).eqSymm
      (rationalEq_add_congr ih (rationalEq_of_eq
        (multiply_rationalEq_congr (rationalEq_refl _) (character_at h hi))))

#print axioms character_at
#print axioms weighted_characters

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
