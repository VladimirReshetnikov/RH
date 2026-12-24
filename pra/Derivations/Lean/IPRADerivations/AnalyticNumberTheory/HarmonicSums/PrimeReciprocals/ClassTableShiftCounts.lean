import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelShifts
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelCounts

/-! # Comparing two input labels by a reversible kernel shift -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (labelColumn label_column_at)

variable {M : PRAModel} {x : M.V} {E e d D T S R m H I J L j k : PTm 1} {act : PTm 3}

theorem count_shift (ord : orderData E e d D ∈ theory M x)
    (pair : kernelPair E e d T S R m H I J L ∈ theory M x)
    (move : ∀ a, (classBit E e d D a ≐ one) ∈ theory M x →
      (inst3 act (kernelAddress E e d D T m a) j (var 0) ≐ inst3 act a k (var 0)) ∈ theory M x)
    (i : PTm 1) :
    (inst2 (labelCount E e d D act i) j (var 0) ≐
      inst2 (labelCount E e d D act i) k (var 0)) ∈ theory M x := by
  suffices eq : ((ClassMask.mk E e d D (labelColumn act k) i).count ≐
      (ClassMask.mk E e d D (labelColumn act j) i).count) ∈ theory M x by
    ipra_derive [eq]
    exact ipra_chain [labelCount_at _ _ _ _ _ _ _,eq.eqSymm,(labelCount_at _ _ _ _ _ _ _).eqSymm]
  refine count_eq (F := shift E e d D T m) (G := shift E e d D S m) ord ord ?_ ?_
  · intro a on hit
    dsimp only
    rw [label_column_at] at hit
    rw [shift_at,shift_at,label_column_at,← mem_and_iff,← mem_and_iff]
    ipra_derive [ord,pair,on,step := move a on,hit]
    ipra_rcases kernel_permutation ord pair on as ⟨_,active,back⟩
    exact ipra_and [active,step.eqTrans hit,back]
  · intro a on hit
    dsimp only
    rw [label_column_at] at hit
    rw [shift_at,shift_at,label_column_at,← mem_and_iff,← mem_and_iff]
    have p := ipra_fact [ord,pair,on] =>
      kernel_permutation ord (kernelPair_swap ord.andE₁.andE₁ pair) on
    have active := ipra_fact [p] => p.andE₂.andE₁
    have back := ipra_fact [p] => p.andE₂.andE₂
    ipra_derive [active,back,step := move _ active,hit]
    ipra_rw [back] at step using [subst_inst3]
    exact ipra_and [active,step.eqSymm.eqTrans hit,back]

#print axioms count_shift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
