import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.CollisionCredit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeProductFloor
import IPRADerivations.Foundations.CeilingDivision
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # A prime-power multiple of a product in a generated model

Each factor may fall short by the same credit. One power of the
prime absorbs all the credits, rounding the exponent only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated all_iff)
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuationOrder (prepaid_product)

variable {M : PRAModel} {x : M.V}

theorem augmented_product (gen : Generated M x) (f : PTm 2) (p L U J z : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x) (cover : le (two*L*U) (p*J) ∈ theory M x)
    (terms : ∀ j : PTm 1, lt j L ∈ theory M x →
      atLeast p (k - ZT.ofNat (collisionCredit p U)) (inst2 f j z) ∈ theory M x) :
    atLeast p (ZT.ofNat L*k)
      (RationalArithmetic.multiply (RationalPrimeValuation.ratio p J zero)
        (RationalFiniteProduct.product f L z)) ∈ theory M x := by
  let w := collisionCredit p U
  let b := k - ZT.ofNat w
  have rows : Fm.all (lt (var 0) (Syn.shift L) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift b.pos,Syn.shift b.neg⟩
        (inst2 f (var 0) (Syn.shift z))) ∈ theory M x := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_atLeast,ZT.subst,subst_inst2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact terms
  ipra_derive [hp,cover,rows]
  exact prepaid_product f p L z w J k hp
    (collision_credit_total (le_trans Common.one_le_two hp.andE₁) cover) rows

theorem collision_product (gen : Generated M x) (f : PTm 2) (p L U z : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x)
    (terms : ∀ j : PTm 1, lt j L ∈ theory M x →
      atLeast p (k - ZT.ofNat (collisionCredit p U)) (inst2 f j z) ∈ theory M x) :
    let J := ceilDiv (two*L*U) p
    atLeast p (ZT.ofNat L*k)
      (RationalArithmetic.multiply (RationalPrimeValuation.ratio p J zero)
        (RationalFiniteProduct.product f L z)) ∈ theory M x := by
  intro J
  refine augmented_product gen f p L U J z k hp ?_ terms
  ipra_derive [hp]
  exact ceilDiv_mul _ _ (le_trans Common.one_le_two hp.andE₁)

#print axioms augmented_product
#print axioms collision_product

end LeanProofs.IPRA.Analysis.GradedExponential
