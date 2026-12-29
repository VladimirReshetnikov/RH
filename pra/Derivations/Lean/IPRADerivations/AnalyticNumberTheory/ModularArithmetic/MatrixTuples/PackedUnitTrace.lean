import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConjugateWeight

/-! # Trace weights for the action of a single packed unit

A matrix reader acts on the left and right by one given unit. This
suffices to transport conjugation through the reader, even on
singular codes. A reader extended by zero off the units can use
these laws without representing products of arbitrary nonunits. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open RationalMatrixAlgebra
open RationalIntegralProjection (traceWeights traceWeights_conjugate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V : PTm 2} {p m G H s x O j : PTm n}

def actsByUnit (V : PTm 2) (p m G s x : PTm n) :=
  matEq (inst2 V (unit p m) x) (identityMat s) s s ⋏
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift m)) ⟶
    let M := Syn.shift m
    let P := Syn.shift p
    let K := Syn.shift G
    let X := Syn.shift x
    let L := Syn.shift s
    let A := inst2 V K X
    let B := inst2 V (var 0) X
    matEq (inst2 V (mul P M M M K (var 0)) X) (matMul A B L L L) L L ⋏
    matEq (inst2 V (mul P M M M (var 0) K) X) (matMul B A L L L) L L)

ipra_subst actsByUnit [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_identityMat,subst_unit,
  subst_inst2,subst_size,subst_mul,subst_matMul]

theorem actsByUnit.atCode (v : Γ ⊢[PRAAx] actsByUnit V p m G s x)
    (hj : Γ ⊢[PRAAx] lt j (size p m m)) :
    let A := inst2 V G x
    let B := inst2 V j x
    Γ ⊢[PRAAx] matEq (inst2 V (mul p m m m G j) x) (matMul A B s s s) s s ⋏
      matEq (inst2 V (mul p m m m j G) x) (matMul B A s s s) s s := by
  have h := v.andE₂
  ipra_elim h at j with [hj] using [subst_size,subst_matEq,subst_inst2,subst_mul,subst_matMul]

theorem actsByUnit.inverse (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m G H) (v : Γ ⊢[PRAAx] actsByUnit V p m G s x) :
    let A := inst2 V G x
    let B := inst2 V H x
    Γ ⊢[PRAAx] matEq (matMul A B s s s) (identityMat s) s s ⋏
      matEq (matMul B A s s s) (identityMat s) s s := by
  have u := actsByUnit.atCode v b.andE₂.andE₁
  refine .andI (matEq_trans (matEq_symm u.andE₁) ?_) (matEq_trans (matEq_symm u.andE₂) ?_)
  · ipra_rw [basisChange_reverse hp b] using [subst_matEq,subst_inst2]
    exact v.andE₁
  · ipra_rw [b.andE₂.andE₂] using [subst_matEq,subst_inst2]
    exact v.andE₁

theorem actsByUnit.conjugation (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m G H) (v : Γ ⊢[PRAAx] actsByUnit V p m G s x)
    (hj : Γ ⊢[PRAAx] lt j (size p m m)) :
    let A := inst2 V G x
    let B := inst2 V H x
    Γ ⊢[PRAAx] matEq (inst2 V (conjugate p m G H j) x)
      (matMul (matMul A (inst2 V j x) s s s) B s s s) s s := by
  have r := (actsByUnit.atCode v (conjugate_lt m G H j (le_trans Common.one_le_two hp))).andE₂
  ipra_rw [conjugate_mul j hp b.andE₂.andE₂] at r using [subst_matEq,subst_inst2]
  have e := matEq_trans (matEq_symm r) (actsByUnit.atCode v hj).andE₁
  exact matEq_trans (matEq_symm (matMul_inverse_pair_right _ _ (actsByUnit.inverse hp b v).andE₁))
    (matMul_congr_left _ _ _ _ e)

theorem actsByUnit.trace (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m G H) (v : Γ ⊢[PRAAx] actsByUnit V p m G s x)
    (comm : let A := inst2 V G x
      Γ ⊢[PRAAx] matEq (matMul O A s s s) (matMul A O s s s) s s)
    (hj : Γ ⊢[PRAAx] lt j (size p m m)) :
    let w := traceWeights V O s (size p m m) x
    Γ ⊢[PRAAx] MasterCertificate.entry w (conjugate p m G H j) ≐
      MasterCertificate.entry w j :=
  traceWeights_conjugate hj (conjugate_lt _ _ _ _ (le_trans Common.one_le_two hp))
    comm (actsByUnit.inverse hp b v).andE₂ (actsByUnit.conjugation hp b v hj)

#print axioms actsByUnit.atCode
#print axioms actsByUnit.inverse
#print axioms actsByUnit.conjugation
#print axioms actsByUnit.trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
