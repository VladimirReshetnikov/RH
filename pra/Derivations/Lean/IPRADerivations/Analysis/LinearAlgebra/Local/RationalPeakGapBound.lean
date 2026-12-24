import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMixedTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakExponent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRigidity
import IPRADerivations.Foundations.GeneratedModels.BoxComplementBound

/-! # A uniform exponent bound from one-step height tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory box_complement cellBox cellBox_at)
open RationalStarAlgebraTraceForm (algMul)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q B C T : PTm 1}

abbrev peakCell (p : OrderProgram) (S n q : PTm 1) (V : PTm 2) (i j : PTm 1) :=
  orbitValue p S n q V (cellBox i j)

/-- Height tests for the seed orbits. The bounds involve single cells,
mixed pairs and multiplication by one cell at a time. -/
structure PeakBounds (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1)
    (V : PTm 2) (B C T : PTm 1) : Prop where
  positive : le one B ∈ theory M x
  gap : le (two * B * C) T ∈ theory M x
  inverse : le (unitSize p.d p.D (unitInverse p.E p.e p.d (orbitValue p S n q V one))) C ∈ theory M x
  first : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    le (T * unitSize p.d p.D p.e) (unitSize p.d p.D (peakCell p S n q V i j)) ∈ theory M x
  pairs : ∀ i j k l, lt i n ∈ theory M x → lt j q ∈ theory M x →
    lt k n ∈ theory M x → lt l q ∈ theory M x →
    ((i ≐ k) ∈ theory M x ∧ (j ≐ l) ∈ theory M x) ∨
      le (unitSize p.d p.D (algMul p.E p.d (peakCell p S n q V i j)
        (peakCell p S n q V k l))) B ∈ theory M x
  expands : ∀ {z}, UnitColumn M x p z →
    ∃ k l, lt k n ∈ theory M x ∧ lt l q ∈ theory M x ∧
      le (T * unitSize p.d p.D z)
        (unitSize p.d p.D (algMul p.E p.d (peakCell p S n q V k l) z)) ∈ theory M x

theorem PeakBounds.expansion (h : PeakBounds M x p S n q V B C T)
    (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    {i j : PTm 1} (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    UnitExpansion M x p (peakCell p S n q V i j) T := by
  intro z a
  obtain ⟨k,l,hk,hl,big⟩ := h.expands a
  have v := t.orbitMonomial_unit (cellBox k l) n u
  rcases h.pairs k l i j hk hl hi hj with ⟨ei,ej⟩ | small
  · left
    have e : matEq (peakCell p S n q V k l) (peakCell p S n q V i j) p.d one ∈ theory M x := by
      apply orbitMonomial_congr
      intro r s _ _
      rw [cellBox_at,cellBox_at]
      ipra_derive [ei,ej]
      exact congrMul (Common.congrEqb ei (.eqRefl _)) (Common.congrEqb ej (.eqRefl _))
    have eq := (v.mul a t.source).size_congr ((t.orbitMonomial_unit (cellBox i j) n u).mul a t.source) (by
      ipra_derive [ord := t.source,e]
      ipra_alg_expr ord.andE₁.andE₁ with [e]
      rw [e])
    exact ipra_fact [big,eq] => le_congr (.eqRefl _) eq big
  right
  refine ⟨_,v,big,?_⟩
  have den := ((t.orbitMonomial_unit one n u).inverse t.source).1
  ipra_derive [small,b := h.positive,c := den.size_pos t.source,cap := h.inverse,gap := h.gap]
  have low := lt_congr (one_mul _) (.eqRefl _)
    (Order.mul_lt_mul_right (a := one) (b := two) b (le_refl two))
  have scale := le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (two * B) (le_trans c cap))
  exact lt_of_le_of_lt small (lt_of_lt_of_le low (le_trans scale gap))

def sizeReader (p : OrderProgram) : PTm 2 :=
  unitSize (inst1 p.d (var 1)) (inst1 p.D (var 1)) (var 0)

theorem sizeReader_at (p : OrderProgram) (v : PTm 1) :
    inst2 (sizeReader p) v (var 0) = unitSize p.d p.D v := by
  simp only [inst2,sizeReader,subst_unitSize,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

theorem PeakBounds.exponents (h : PeakBounds M x p S n q V B C T)
    (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n) (pos : le one q ∈ theory M x) :
    OrbitGapBound M x p S n q V (sizeReader p) := by
  intro v A F a same ratio
  obtain ⟨i,j,m,D,hi,hj,fill,off,mn,all⟩ := box_complement t.positive pos same
  have mix : MixedCells M x p S n q V (peakCell p S n q V i j) B D := by
    intro k l hk hl
    rcases h.pairs i j k l hi hj hk hl with ⟨ei,ej⟩ | small
    · left
      ipra_derive [ei,ej,off]
      exact (congrInst3 D ei ej (.eqRefl _)).eqSymm.eqTrans off
    exact .inr small
  have weights := u.mixed_table t (t.orbitMonomial_unit _ n u) mix
  have bound := u.peak_exponent t a (h.expansion u t hi hj) (h.first i j hi hj)
    h.positive h.gap h.inverse mn (u.complement_product t ratio fill) weights
  intro k l hk hl
  rw [sizeReader_at]
  obtain ⟨left,right⟩ := all k l hk hl
  exact ⟨ipra_fact [left,bound] => le_trans left bound,ipra_fact [right,bound] => le_trans right bound⟩

#print axioms PeakBounds.expansion
#print axioms sizeReader_at
#print axioms PeakBounds.exponents

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
