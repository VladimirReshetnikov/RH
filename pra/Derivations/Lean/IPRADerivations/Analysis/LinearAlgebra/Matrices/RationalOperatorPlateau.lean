import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankPlateau
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans

/-! # A bounded pause in the growth of an operator span

Add b operators at a time. At some multiple N of b with N ≤ m²b,
every one of the next b operators is already spanned. In particular
any two linear tests agreeing on the prefix agree on the next block. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalOperatorColumns

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image)
open RationalMatrixAlgebra
open RationalTensorPower (span subst_span)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def args (m b x : PTm n) := pairT m (pairT b x)
private def width : PTm 2 := var 0 * fstT (sndT (var 1))
private def stage (F : PTm 2) : PTm 2 :=
  pack F (fstT (var 1)) width (sndT (sndT (var 1)))

private theorem width_at (m b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 width i (args m b x) ≐ i*b := by
  unfold args
  ipra_eval! [width,PTm.subst_mul]

private theorem stage_at (F : PTm 2) (m b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (stage F) i (args m b x) ≐ pack F m (i*b) x := by
  unfold args
  ipra_eval! [stage,width,subst_pack,PTm.subst_mul]

def plateau (F : PTm 2) (m b x : PTm n) :=
  RationalRankPlateau.index (stage F) width (identityMat (m*m)) (m*m) (args m b x)*b

ipra_subst plateau [RationalRankPlateau.subst_index,subst_identityMat,PTm.subst_mul,args,subst_pairT]

theorem plateau_le (F : PTm 2) (m b x : PTm n) :
    Γ ⊢[PRAAx] le (plateau F m b x) ((m*m)*b) :=
  mul_le_mul_right b (RationalRankPlateau.index_spec (stage F) width (args m b x)
    (sym (m*m)) (pivots _)).andE₁

theorem plateau_fixes (F : PTm 2) (m b x : PTm n) :
    let N := plateau F m b x
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (span (pack F m N x) d N) (pack F m (N+b) x) d d (N+b))
      (pack F m (N+b) x) d (N+b) := by
  let d := m*m
  let i := RationalRankPlateau.index (stage F) width (identityMat d) d (args m b x)
  have grow : Γ ⊢[PRAAx] matEq
      (matMul (span (inst2 (stage F) (succ i) (args m b x)) d (inst2 width (succ i) (args m b x)))
        (inst2 (stage F) i (args m b x)) d d (inst2 width i (args m b x)))
      (inst2 (stage F) i (args m b x)) d (inst2 width i (args m b x)) := by
    ipra_rw [stage_at,stage_at,width_at,width_at] using [subst_matEq,subst_matMul,subst_span]
    exact fixes_prefix F m x (mul_le_mul_right b (le_succ_self i))
  have fix : Γ ⊢[PRAAx] matEq
      (matMul (span (inst2 (stage F) i (args m b x)) d (inst2 width i (args m b x)))
        (inst2 (stage F) (succ i) (args m b x)) d d (inst2 width (succ i) (args m b x)))
      (inst2 (stage F) (succ i) (args m b x)) d (inst2 width (succ i) (args m b x)) :=
    RationalRankPlateau.fixes_next (stage F) width _ (sym d) (pivots d) grow
  ipra_rw [stage_at,stage_at,width_at,width_at,succ_mul] at fix using
    [subst_matEq,subst_matMul,subst_span,subst_pack]
  exact fix

theorem agree_of_span {A B X Y d r k l : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul (span X d k) Y d d l) Y d l)
    (eq : Γ ⊢[PRAAx] matEq (matMul A X r d k) (matMul B X r d k) r k) :
    Γ ⊢[PRAAx] matEq (matMul A Y r d l) (matMul B Y r d l) r l := by
  have e := (image X k (Γ := Γ) (sym d) (pivots d)).andE₂.andE₁
  have h := matEq_trans (matEq_symm fix) (matMul_congr_left Y d d l (matEq_symm e))
  refine matEq_trans (matMul_congr_right A r d l h) (matEq_trans ?_
    (matMul_congr_right B r d l (matEq_symm h)))
  ipra_mat_mul [eq]

#print axioms plateau_le
#print axioms plateau_fixes
#print axioms agree_of_span

end LeanProofs.IPRA.Analysis.RationalOperatorColumns
