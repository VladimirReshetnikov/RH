import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockScan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPrefix

/-! # The retraction and trace invariant of the block scan

A pivot adds exactly one block to the trace. A failed pivot
leaves the retraction unchanged and certifies that the new
column is already fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add)
open RationalAlgebra (add_congr)
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_zero matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A u v h i st : PTm n}

def stage (E a A u v h i C r : PTm n) :=
  let P := matMul A C (u*h) (v*h) (u*h)
  isBlockAlgMat E a v u h C ⋏ fixes A C u v h i ⋏
    matEq (matMul P P (u*h) (u*h) (u*h)) P (u*h) (u*h) ⋏
    matTrace P (u*h) ≐ natCode (h*r)

def good (E a A u v h i st : PTm n) :=
  stage E a A u v h i (fstT st) (sndT st)

ipra_subst stage [subst_matMul,subst_isBlockAlgMat,subst_fixes,subst_matEq,subst_matTrace,subst_natCode]
ipra_subst good [subst_stage]

theorem start (E a A u v h : PTm n) :
    Γ ⊢[PRAAx] good E a A u v h zero (scan A u v h zero) := by
  unfold good
  ipra_rw* [scan_zero,fst_pair,snd_pair] using [subst_stage]
  have z := matMul_zero_right (Γ := Γ) (u*h) (v*h) (u*h) A
  refine .andI (isBlockAlgMat_zero E a v u h) (.andI (fixes_zero _ _ _ _ _) (.andI ?_ ?_))
  · exact matEq_trans (matMul_congr_right _ _ _ _ z)
      (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm z))
  · ipra_rw [mul_zero h] using [subst_natCode]
    exact (matTrace_congr_matEq z).eqTrans (matTrace_zero _)

theorem advance (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hi : Γ ⊢[PRAAx] lt i v)
    (ih : Γ ⊢[PRAAx] good E a A u v h i st) :
    Γ ⊢[PRAAx] good E a A u v h (succ i) (step A u v h i st) := by
  let C := fstT st
  let Z := residual A C u v h i
  have alg := (isRatField_comm field).andE₁
  unfold good stage at ih
  ipra_rcases ih as ⟨hc,old,idem,tr⟩
  have hz := residual_field alg ha hc hi
  unfold step
  ipra_rcases lt_or_eq_of_le (firstBlockPivot_le Z u h) as hit | miss
    with [field,alg,ha,hc,hi,hz,old,idem,tr]
  · have pivot := pivot_success field hz hit
    have change := extend_step (J := selector v h i) idem pivot.andE₂
    unfold good
    ipra_rw* [sel_zero (eqb_of_ne (Common.ne_of_lt hit)),fst_pair,snd_pair] using [subst_stage]
    refine .andI (extend_field alg ha hc hi pivot.andE₁)
      (.andI (fixes_extend _ old change.andE₁) (.andI change.andE₂.andE₁ ?_))
    refine change.andE₂.andE₂.eqTrans ((add_congr tr (.eqRefl _)).eqTrans ?_)
    ipra_rw [mul_succ] using [subst_natCode]
    exact natCode_add _ _
  · ipra_rw [sel_one (eqb_of_eq miss)] using [subst_good]
    exact .andI hc (.andI (fixes_succ old (fixed_of_zero (pivot_zero field hz miss)))
      (.andI idem tr))

#print axioms start
#print axioms advance

end LeanProofs.IPRA.Analysis.RationalBlockRank
