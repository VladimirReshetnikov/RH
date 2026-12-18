import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters
import IPRADerivations.Core.SpecializeTactic

/-! # Adding projected characters over a common list of summands

If each label gives equal traces against the two operator lists,
the total projections give equal traces. This calculation only needs
linearity, so it also applies to nonorthogonal decompositions. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right matAdd subst_matAdd)
open RationalDivision (rationalEq_of_eq rationalEq_add_congr)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_zero matTrace_add matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V E F : PTm 2} {P Q R S m b N x y u v J : PTm n}

theorem characters_congr (a : Γ ⊢[PRAAx] matEq P R m m) (e : Γ ⊢[PRAAx] matEq Q S b b)
    (h : Γ ⊢[PRAAx] characters U V N P Q m b x y) :
    Γ ⊢[PRAAx] characters U V N R S m b x y := by
  unfold characters
  ipra_enter [hi] with [h,a,e] using [subst_characters,subst_matEq,subst_rationalEq,subst_matTrace,
    subst_matMul,subst_inst2]
  exact rationalEq_congr (matTrace_congr_matEq (matMul_congr_right _ _ _ _ a))
    (matTrace_congr_matEq (matMul_congr_right _ _ _ _ e)) (character_at h hi)

theorem characters_zero (U V : PTm 2) (N m b x y : PTm n) :
    Γ ⊢[PRAAx] characters U V N (zeroMat m m) (zeroMat b b) m b x y := by
  unfold characters
  ipra_enter [_hi] using [subst_zeroMat,subst_rationalEq,subst_matTrace,subst_matMul,subst_inst2]
  exact rationalEq_of_eq ((matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans
    ((matTrace_zero _).eqTrans ((matTrace_zero _).eqSymm.eqTrans
      (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqSymm)))

private theorem pair_add (A P R m : PTm n) : Γ ⊢[PRAAx]
    matTrace (matMul A (matAdd P R m m) m m m) m ≐
      RationalArithmetic.add (matTrace (matMul A P m m m) m) (matTrace (matMul A R m m m) m) :=
  (matTrace_congr_matEq (matMul_add_right _ _ _ _ _ _)).eqTrans (matTrace_add _ _ _)

theorem characters_add (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (g : Γ ⊢[PRAAx] characters U V N R S m b x y) :
    Γ ⊢[PRAAx] characters U V N (matAdd P R m m) (matAdd Q S b b) m b x y := by
  unfold characters
  ipra_enter [hi] with [h,g] using [subst_characters,subst_matAdd,subst_rationalEq,subst_matTrace,
    subst_matMul,subst_inst2]
  exact rationalEq_congr (pair_add _ _ _ _).eqSymm (pair_add _ _ _ _).eqSymm
    (rationalEq_add_congr (character_at h hi) (character_at g hi))

def labelCharacters (U V E F : PTm 2) (N J m b x y u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ characters U V (Syn.shift N)
    (inst2 E (var 0) (Syn.shift u)) (inst2 F (var 0) (Syn.shift v))
    (Syn.shift m) (Syn.shift b) (Syn.shift x) (Syn.shift y))

ipra_subst labelCharacters [Syn.shift_subst,Syn.subst_shift,subst_characters,subst_inst2]

theorem labels_at {j : PTm n} (h : Γ ⊢[PRAAx] labelCharacters U V E F N J m b x y u v)
    (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] characters U V N (inst2 E j u) (inst2 F j v) m b x y := by
  unfold labelCharacters at h
  ipra_specialize h at j as g with [hj] using [subst_characters,subst_inst2]
  exact g

theorem sum_characters (h : Γ ⊢[PRAAx] labelCharacters U V E F N J m b x y u v) :
    Γ ⊢[PRAAx] characters U V N (matSum E J u m) (matSum F J v b) m b x y := by
  ipra_binduct_upto J using [subst_characters,subst_matSum]
  · exact characters_congr (matEq_symm (matSum_zero _ _ _)) (matEq_symm (matSum_zero _ _ _))
      (characters_zero _ _ _ _ _ _ _)
  · ipra_step [ih,hj] with [h] using [subst_labelCharacters,subst_characters,subst_matSum]
    exact characters_congr (matEq_symm (matSum_succ _ _ _ _)) (matEq_symm (matSum_succ _ _ _ _))
      (characters_add ih (labels_at h hj))

theorem characters_of_sum (h : Γ ⊢[PRAAx] labelCharacters U V E F N J m b x y u v)
    (p : Γ ⊢[PRAAx] matEq P (matSum E J u m) m m) (q : Γ ⊢[PRAAx] matEq Q (matSum F J v b) b b) :
    Γ ⊢[PRAAx] characters U V N P Q m b x y :=
  characters_congr (matEq_symm p) (matEq_symm q) (sum_characters h)

#print axioms characters_congr
#print axioms characters_add
#print axioms sum_characters
#print axioms characters_of_sum

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
