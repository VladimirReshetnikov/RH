import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalanceComparison
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AllTestVariation

/-! # Quadratic variation bound for the balance test

Each coordinate contributes at most 4d changes, regardless of the
length of the line or the size of the balance constant. The maximum
in the height needs no extra variation estimate. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis)
open RowVariation (boundedIndicator)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1}

def balanceOn (E d C : PTm 1) (X : PTm 2) : PTm 2 :=
  let y := (var 1 : PTm 2)
  balancedBit (inst1 E y) (inst1 d y) (inst1 C y) X

def balanceCost {n : ℕ} (d : PTm n) := ((d+d)+(d+d))*d

theorem balanceOn_at (E d C : PTm 1) (X : PTm 2) (i : PTm 1) :
    inst2 (balanceOn E d C X) i (var 0) = balancedBit E d C (inst2 X i (var 0)) := by
  simp only [inst2,balanceOn,subst_balancedBit,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem IntegralLine.balance (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x) (hd : le one d ∈ theory M x) (C : PTm 1) :
    boundedIndicator M x (balanceOn E d C X) N (balanceCost d) := by
  refine boundedIndicator.of_all ?_ (line.comparison base C) ?_
  · intro i _
    rw [balanceOn_at]
    exact of_derivation .nil (balancedBit_cases _ _ _ _)
  intro i _
  rw [balanceOn_at,balancedBit_iff_coordinates E C _ hd]
  simp only [balanceTests_at]
  constructor
  · intro h j hj
    exact ipra_fact [a := h j hj] => eqb_of_eq a
  · intro h j hj
    exact ipra_fact [a := h j hj] => Common.eq_of_eqb a

#print axioms balanceOn_at
#print axioms IntegralLine.balance

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
