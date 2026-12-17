import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignPermutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation

/-! # A sign-reversing permutation on one group of matrices

Outside the group, the masked family is zero. Extend the local
permutation there by the identity, without any conditions on the
original matrices or on the programs off the group. It suffices
that the forward map stays in the group and has a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular
open RationalMatrixAlgebra
open RationalPermutationSum (onFiber fiberLaw fiberData subst_fiberLaw subst_fiberData
  onFiber_hit onFiber_miss fiberLaw_at permutes_of_forward)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X p q : PTm 2} {N s j z x u i : PTm n}

def fiberSigns (tag X p : PTm 2) (N s j z x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift j ⟶
    matEq (inst2 X (inst2 p (var 0) (Syn.shift u)) (Syn.shift x))
      (matNeg (inst2 X (var 0) (Syn.shift x)) (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

def fiberReversal (tag X p q : PTm 2) (N s j z x u : PTm n) :=
  fiberLaw tag p q N j z u ⋏ fiberSigns tag X p N s j z x u

ipra_subst fiberSigns [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matNeg,subst_inst2]
ipra_subst fiberReversal [subst_fiberLaw,subst_fiberSigns]

private theorem negative_nil (s : PTm n) :
    Γ ⊢[PRAAx] matEq (zeroMat s s) (matNeg (zeroMat s s) s s) s s :=
  matEq_trans (matEq_symm (matAdd_neg_cancel (zeroMat s s) s s)) (matAdd_zero_left _ _ _)

theorem kept_sign (h : Γ ⊢[PRAAx] fiberReversal tag X p q N s j z x u)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let k := inst2 (onFiber tag p) i (fiberData j z u)
    let w := arguments j s z x
    Γ ⊢[PRAAx] matEq (inst2 (kept tag X) k w) (matNeg (inst2 (kept tag X) i w) s s) s s := by
  dsimp only
  ipra_rcases eq_or_ne (inst2 tag i z) j as hit | miss with [h,hi]
  · have stays := (fiberLaw_at h.andE₁ hi hit).andE₂.andE₁
    have e := congrInst2 (kept tag X) (onFiber_hit p u hit) (.eqRefl (arguments j s z x))
    refine matEq_trans (matEq_of_eq (e.eqTrans (kept_hit X s x stays))) ?_
    refine matEq_trans ?_ (matNeg_congr_matEq (matEq_of_eq (kept_hit X s x hit).eqSymm))
    ipra_elim h.andE₂ at i with [hi,hit] using [fiberSigns,subst_matEq,subst_inst2,subst_matNeg]
  have e := congrInst2 (kept tag X) (onFiber_miss p u miss) (.eqRefl (arguments j s z x))
  have off := kept_miss X s x miss
  exact matEq_trans (matEq_of_eq (e.eqTrans off))
    (matEq_trans (negative_nil s) (matNeg_congr_matEq (matEq_of_eq off.eqSymm)))

theorem reverses_kept (h : Γ ⊢[PRAAx] fiberReversal tag X p q N s j z x u) :
    Γ ⊢[PRAAx] reverses (kept tag X) (onFiber tag p) (onFiber tag q)
      N (arguments j s z x) s (fiberData j z u) := by
  refine .andI (permutes_of_forward h.andE₁) ?_
  ipra_enter [hi] with [h] using [subst_fiberReversal,subst_matEq,subst_inst2,
    subst_arguments,subst_matNeg,subst_fiberData]
  exact kept_sign h hi

theorem grouped_negative (h : Γ ⊢[PRAAx] fiberReversal tag X p q N s j z x u) :
    let M := inst2 (grouped tag X) j (groups N s z x)
    Γ ⊢[PRAAx] matEq M (matNeg M s s) s s :=
  reversed_value (matEq_of_eq (grouped_at _ _ _ _ _ _ _)) (reverses_kept h)

#print axioms kept_sign
#print axioms reverses_kept
#print axioms grouped_negative

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
