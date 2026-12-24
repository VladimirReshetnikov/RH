import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTrialVariation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedBit
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ConjunctionVariation

/-! # The product of the trial bits on an integral line

Read the same rectangular table in two ways. Fixing a trial index
gives a test with bounded variation. Fixing a position gives the
factors of the selection program at that position. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open GeneratedModels.TermHull (bounded)
open RowVariation (conjunction conjunction_at boundedIndicator)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1} {e D : PTm 1}

def trialProduct (E e d D C : PTm 1) (X : PTm 2) :=
  conjunction (trialTests E e d D C X) (trials d D C)

theorem trialProduct_at (M : PRAModel) (x : M.V) (E e d D C : PTm 1) (X : PTm 2) (i : PTm 1) :
    (inst2 (trialProduct E e d D C X) i (var 0) ≐
      ap2 (prodF passesBody) (trials d D C) (selectionData E e d D C (inst2 X i (var 0)))) ∈ theory M x := by
  unfold trialProduct
  rw [conjunction_at]
  let F := trialTests E e d D C X
  let z := selectionData E e d D C (inst2 X i (var 0))
  have all := bounded M x
    (inst2 (rowB F) (var 0) (Syn.shift (pairT i (var 0))) ≐
      inst2 passesBody (var 0) (Syn.shift z)) trivial (trials d D C) (by
        intro k _
        simp only [Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
        ipra_derive []
        refine (Fubini.row_pt F i k (var 0)).eqTrans ?_
        unfold F
        rw [trialTests_at]
        exact (passesBody_at E e d D C (inst2 X i (var 0)) k).eqSymm)
  exact ipra_fact [all] => prod_congr_bounded _ _ _ _ _ all

theorem IntegralLine.trial_product (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x) (D C : PTm 1) :
    boundedIndicator M x (trialProduct E e d D C X) N (trialCost d * trials d D C) :=
  boundedIndicator.prod (fun k _ => line.trial_test base ie hd D C k)

#print axioms trialProduct_at
#print axioms IntegralLine.trial_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
