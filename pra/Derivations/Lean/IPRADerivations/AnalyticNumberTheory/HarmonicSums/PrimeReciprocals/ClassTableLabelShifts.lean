import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBalancedLabels

/-! # Balance by translations of the active class list

For each input, a shift of class addresses restores the output
at input zero. A paired kernel provides the inverse shift. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (label_column_at)

def shift (E e d D T m : PTm 1) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  kernelAddress (up E) (up e) (up d) (up D) (up T) (up m) (var 0)

theorem shift_at (E e d D T m i : PTm 1) :
    inst2 (shift E e d D T m) i (var 0) = kernelAddress E e d D T m i := by
  simp only [shift,inst2,subst_kernelAddress,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {E e d D r : PTm 1} {act : PTm 3}

theorem balanced_of_shifts (ord : orderData E e d D ∈ theory M x)
    (shifts : ∀ j, lt j r ∈ theory M x → ∃ T S R m H I J L,
      kernelPair E e d T S R m H I J L ∈ theory M x ∧
      ∀ a, (classBit E e d D a ≐ one) ∈ theory M x →
        (inst3 act (kernelAddress E e d D T m a) j (var 0) ≐ inst3 act a zero (var 0)) ∈ theory M x) :
    balanced M x E e d D r act := by
  intro i j _ hj
  obtain ⟨T,S,R,m,H,I,J,L,pair,move⟩ := shifts j hj
  refine count_eq (F := shift E e d D T m) (G := shift E e d D S m) ord ord ?_ ?_
  · intro a on hit
    dsimp only
    rw [label_column_at] at hit
    rw [shift_at,shift_at,label_column_at]
    rw [← mem_and_iff,← mem_and_iff]
    ipra_derive [ord,pair,on,step := move a on,hit]
    ipra_rcases kernel_permutation ord pair on as ⟨_,active,back⟩
    exact ipra_and [active,step.eqTrans hit,back]
  · intro a on hit
    dsimp only
    rw [label_column_at] at hit
    rw [shift_at,shift_at,label_column_at]
    have p := ipra_fact [ord,pair,on] =>
      kernel_permutation ord (kernelPair_swap ord.andE₁.andE₁ pair) on
    have active := ipra_fact [p] => p.andE₂.andE₁
    have back := ipra_fact [p] => p.andE₂.andE₂
    rw [← mem_and_iff,← mem_and_iff]
    ipra_derive [active,back,step := move _ active,hit]
    ipra_rw [back] at step using [subst_inst3]
    exact ipra_and [active,step.eqSymm.eqTrans hit,back]

#print axioms shift_at
#print axioms balanced_of_shifts

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
