import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Core.BinderTactics

/-! # Matrix products over selected indices

The mask acts on the code of the accumulator. A skipped step preserves
the code exactly, so a later arithmetic reader need not respect an
arbitrary change of representative. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMaskedProduct

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_mul)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul subst_matMul)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg
  inRegAlg_id inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} (b F : PTm 2)
variable {i N y m E e : PTm n}

def advance : PTm 4 :=
  let t := inst2 b (var 0) (var 2)
  let d := var 3
  t * matMul (inst2 F (var 0) (var 2)) (var 1) d d d + monus one t * var 1

def product (N y m : PTm n) :=
  ap3 (recDef (identityMat (var 1)) (advance b F)) N y m

ipra_subst product [subst_ap3]

theorem product_zero (y m : PTm n) :
    Γ ⊢[PRAAx] product b F zero y m ≐ identityMat m := by
  simpa only [product,ap3,subst_identityMat,Syn.subst_var,Matrix.cons_val]
    using rec_zero_vecCons (Γ := Γ) (identityMat (var 1) : PTm 2) (advance b F) ![y,m]

theorem product_succ (i y m : PTm n) :
    let a := product b F i y m
    let t := inst2 b i y
    Γ ⊢[PRAAx] product b F (succ i) y m ≐
      t * matMul (inst2 F i y) a m m m + monus one t * a := by
  simpa only [product,ap3,advance,subst_matMul,subst_inst2,PTm.subst_monus,one,Syn.subst_var,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_add,PTm.subst_mul,Matrix.cons_val]
    using rec_succ_vecCons (Γ := Γ) (identityMat (var 1) : PTm 2) (advance b F) i ![y,m]

theorem product_skip (m : PTm n) (off : Γ ⊢[PRAAx] inst2 b i y ≐ zero) :
    Γ ⊢[PRAAx] product b F (succ i) y m ≐ product b F i y m := by
  refine (product_succ b F i y m).eqTrans ?_
  ipra_rw [off,monus_zero]
  ipra_ring

theorem product_take (m : PTm n) (on : Γ ⊢[PRAAx] inst2 b i y ≐ one) :
    Γ ⊢[PRAAx] product b F (succ i) y m ≐ matMul (inst2 F i y) (product b F i y m) m m m := by
  refine (product_succ b F i y m).eqTrans ?_
  ipra_rw [on,monus_self]
  ipra_ring

def admissible (E e m y i : PTm n) :=
  (inst2 b i y ≐ zero) ⋎ ((inst2 b i y ≐ one) ⋏
    integerRect (inst2 F i y) m m ⋏ inRegAlg E e m (inst2 F i y))

ipra_subst admissible [subst_inst2,subst_integerRect,subst_inRegAlg]

theorem product_closed (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      admissible b F (Syn.shift E) (Syn.shift e) (Syn.shift m) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] integerRect (product b F N y m) m m ⋏ inRegAlg E e m (product b F N y m) := by
  ipra_binduct_upto N using [subst_integerRect,subst_inRegAlg,subst_product]
  · ipra_rw [product_zero] using [subst_integerRect,subst_inRegAlg]
    exact .andI (integer_identity _) (inRegAlg_id _ _ _ alg)
  · ipra_step [ih,hi] with [alg] using [subst_isRatAlg,subst_integerRect,subst_inRegAlg,subst_product]
    have row := rows.allOpen.wk2.impE hi
    unfold admissible at row
    simp only [Syn.shift] at row
    ipra_cases row as [off,on] with [alg,ih]
    · ipra_rw [product_skip b F _ off] using [subst_integerRect,subst_inRegAlg]
      exact ih
    · ipra_rw [product_take b F _ on.andE₁] using [subst_integerRect,subst_inRegAlg]
      exact .andI (integer_mul on.andE₂.andE₁ ih.andE₁) (inRegAlg_mul alg on.andE₂.andE₂ ih.andE₂)

#print axioms subst_product
#print axioms product_zero
#print axioms product_succ
#print axioms product_skip
#print axioms product_take
#print axioms subst_admissible
#print axioms product_closed

end LeanProofs.IPRA.Analysis.RationalMaskedProduct
