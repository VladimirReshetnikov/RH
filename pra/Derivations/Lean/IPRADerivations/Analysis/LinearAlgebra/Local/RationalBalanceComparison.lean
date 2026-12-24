import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLineNormTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedCoordinates
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffinePowerComparison

/-! # Variation of one coordinate test for balance

Compare the magnitude of a signed affine power to a fixed multiple
of the magnitude of a signed determinant. Both have degree at most
the dimension, even at positions where a sign changes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open NaturalMinimum (choose subst_choose)
open RationalColumnComparison (coord subst_coord)
open RationalIntegralBlocks (integerBasis)
open RowVariation (boundedIndicator)
open RowVariation (pull inst2_pull)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1}

def coordTest {n : ℕ} (E d C X j : PTm n) :=
  choose (pw (zabs (coord X j)) d) (pw C d * norm E d X)

ipra_subst coordTest [subst_choose,IntOrder.subst_zabs,subst_coord,subst_norm]

def balanceTests (E d C : PTm 1) (X : PTm 2) : PTm 3 :=
  let y := (var 2 : PTm 3)
  coordTest (inst1 E y) (inst1 d y) (inst1 C y) (inst2 X (var 0) y) (var 1)

theorem balanceTests_at (E d C : PTm 1) (X : PTm 2) (i j : PTm 1) :
    inst3 (balanceTests E d C X) i j (var 0) = coordTest E d C (inst2 X i (var 0)) j := by
  rw [inst3,balanceTests,subst_coordTest]
  simp only [subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  change coordTest (inst1 E (var 0)) (inst1 d (var 0)) (inst1 C (var 0)) (inst2 X i (var 0)) j = _
  rw [inst1_var,inst1_var,inst1_var]

theorem IntegralLine.comparison (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x) (C j : PTm 1) (hj : lt j d ∈ theory M x) :
    boundedIndicator M x (pull (colB (balanceTests E d C X)) (pairT j (var 0))) N ((d+d)+(d+d)) := by
  refine AffineDifference.power_comparison (coord P j) (coord Q j) (pw C d)
    (normTable_differences M x E P Q d N) ?_
  intro i hi
  rw [inst2_pull,inst1_var]
  ipra_derive [a := line.coordinate hi hj,b := line.norm_value base hi]
  refine (Fubini.col_pt _ _ _ _).eqTrans ?_
  rw [balanceTests_at]
  exact Common.congrEqb (congrMonus (congrAp2 powF (.eqRefl _) (zabs_congr (ZT.toZ_eq a)))
    (congrMul (.eqRefl _) b)) (.eqRefl _)

#print axioms subst_coordTest
#print axioms balanceTests_at
#print axioms IntegralLine.comparison

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
