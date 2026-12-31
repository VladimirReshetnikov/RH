import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicInvolution

/-! # Reflection of product generators

In each power basis conjugation fixes the initial column and
interchanges a cyclic shift with its inverse. Both identities
are preserved by the tensor construction, without assumptions
on the relative conductors. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder.CyclicData

open_ipra
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algStar_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m s : PTm n} {A B : CyclicData n}

structure Reflection (Γ : List (Fm PTm n)) (A : CyclicData n) : Prop where
  reverse :
    let h := A.order.dim
    let C := A.order.C
    let T := A.generator.T
    Γ ⊢[PRAAx] matEq (matMul T (matMul C T h h h) h h h) C h h
  fixed :
    let h := A.order.dim
    Γ ⊢[PRAAx] matEq (matMul A.order.C A.generator.X h h one) A.generator.X h one

theorem reflection_binary (a M : PTm n) : Reflection Γ (ofPower (binary a) M) := by
  have pos := degree_bound (Γ := Γ) (le_refl two) (pw_one_le Common.one_le_two a)
  have hh := lt_congr (.eqRefl _) ((mul_comm two (pw two a)).eqTrans (pw_succ two a).eqSymm) pos
  exact ⟨RationalNegacyclic.reverse_shift hh,
    algStar_unit (binary_marked a).andE₁.andE₂.andE₁⟩

theorem reflection_cyclotomic (p M : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (hs : Γ ⊢[PRAAx] le one s) : Reflection Γ (ofPower (cyclotomic p m s) M) := by
  have hh := degree_bound hm hs
  have e := mul_comm (Γ := Γ) m s
  exact ⟨RationalCyclotomic.reverse_shift hs e hh,
    algStar_unit (RationalCyclotomic.star (le_of_lt hh) hs e)⟩

theorem Reflection.tensor (l : Reflection Γ A) (r : Reflection Γ B) :
    Reflection Γ (A.tensor B) := by
  let m := A.order.dim
  let h := B.order.dim
  let T := A.generator.T
  let S := B.generator.T
  let X := A.generator.X
  let Y := B.generator.X
  let C := A.order.C
  let D := B.order.C
  constructor
  · exact ipra_chain matEq_trans [
      matMul_congr_right _ _ _ _ (matMul_matKron C D T S m m m h h h),
      matMul_matKron T S _ _ m m m h h h,matKron_congr_matEq l.reverse r.reverse]
  have act := matMul_matKron (Γ := Γ) C D X Y m m one h h one
  ipra_rw [Common.mul_one_right (one : PTm n)] at act using [subst_matEq,subst_matMul]
  exact matEq_trans act (tensor_vectors l.fixed r.fixed)

#print axioms reflection_binary
#print axioms reflection_cyclotomic
#print axioms Reflection.tensor

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder.CyclicData
