import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTrialProduct

/-! # Uniform variation of the balanced selection test

For dimension d and T listed multipliers the bound is 4d² + (4d² + 2d)T.
Only the dimension, structure bound and balance constant enter it.
The interval length and the two columns defining the line are arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open RowVariation (boundedIndicator)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1} {e D : PTm 1}

def selectionCost {n : ℕ} (d D C : PTm n) :=
  balanceCost d + trialCost d * trials d D C

def selectionOn (E e d D C : PTm 1) (X : PTm 2) : PTm 2 :=
  let y := (var 1 : PTm 2)
  selectedBit (inst1 E y) (inst1 e y) (inst1 d y) (inst1 D y) (inst1 C y) X

theorem selectionOn_at (E e d D C : PTm 1) (X : PTm 2) (i : PTm 1) :
    inst2 (selectionOn E e d D C X) i (var 0) = selectedBit E e d D C (inst2 X i (var 0)) := by
  simp only [selectionOn,inst2,subst_selectedBit,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

theorem IntegralLine.selection (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x) (D C : PTm 1) :
    boundedIndicator M x (selectionOn E e d D C X) N (selectionCost d D C) := by
  refine ((line.balance base hd C).mul (line.trial_product base ie hd D C)).congr ?_
  intro i _
  rw [inst2_mul,balanceOn_at,selectionOn_at]
  ipra_derive [h := trialProduct_at M x E e d D C X i]
  exact congrMul (.eqRefl _) h

open RationalAffineDeterminant (column subst_column integer_column retained_basis retained_rect)
open RationalMatrixAlgebra (matEq_refl)
open ModelCompleteness (pra_of_models)

def affineColumn (P Q d : PTm 1) : PTm 2 :=
  let y := (var 1 : PTm 2)
  column (inst1 P y) (inst1 Q y) (inst1 d y) (var 0)

theorem affineColumn_at (P Q d i : PTm 1) :
    inst2 (affineColumn P Q d) i (var 0) = column P Q d i := by
  simp only [affineColumn,inst2,subst_column,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

theorem affine_integral (N : PTm 1)
    (hp : integerRect P d one ∈ theory M x) (hq : integerRect Q d one ∈ theory M x) :
    IntegralLine M x (affineColumn P Q d) P Q d N where
  origin := hp
  direction := hq
  integral i _ := by
    rw [affineColumn_at]
    exact ipra_fact [hp,hq] => integer_column i hp hq
  value i _ := by
    rw [affineColumn_at]
    exact of_derivation .nil (matEq_refl _ _ _)

theorem selection_variation (E e d D C P Q N : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect e d one ⟶
      integerRect P d one ⟶ integerRect Q d one ⟶ le one d ⟶
      le (RowVariation.V (selectionOn E e d D C (affineColumn P Q d)) N (var 0))
        (selectionCost d D C)) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial⟩)))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  intro base ie hp hq hd
  have line := affine_integral (M := M) (x := x) (P := P) (Q := Q) (d := d) N hp hq
  exact (line.selection (E := E) (e := e) base ie hd D C).prefix
    (of_derivation .nil (le_refl _))

#print axioms selectionOn_at
#print axioms affineColumn_at
#print axioms affine_integral
#print axioms selection_variation
#print axioms IntegralLine.selection

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
