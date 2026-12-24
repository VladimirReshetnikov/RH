import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ProgressionSignCounts
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.VariationProduct

/-! # Variation bounds for tests on a finite line

Record a bit bound and the existence of a decreasing term paying
for every change. Conjunction adds the initial allowances and
complementation preserves them. The witnesses stay internal to
each proof. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalDistance (absd absd_congr)
open LeanProofs.IPRA.SumTactics (inst2_one inst2_add inst2_mul inst2_monus)

structure boundedIndicator (M : PRAModel) (x : M.V) (f : PTm 2) (N K : PTm 1) : Prop where
  bit : ∀ i, le i N ∈ theory M x → le (inst2 f i (var 0)) one ∈ theory M x
  witness : ∃ g, controls M x f g N (var 0) ∧ le (inst2 g zero (var 0)) K ∈ theory M x

variable {M : PRAModel} {x : M.V} {f a : PTm 2} {N K J q r s L : PTm 1}

theorem boundedIndicator.mul (hf : boundedIndicator M x f N K) (ha : boundedIndicator M x a N J) :
    boundedIndicator M x (f * a) N (K+J) := by
  obtain ⟨g,hg,kg⟩ := hf.witness
  obtain ⟨b,hb,jb⟩ := ha.witness
  refine ⟨?_,g+b,hg.mul hb hf.bit ha.bit,?_⟩
  · intro i hi
    rw [inst2_mul]
    ipra_derive [u := hf.bit i hi,v := ha.bit i hi]
    exact le_trans (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ u)) v
  · rw [inst2_add]
    exact ipra_fact [kg,jb] => add_le_add₂ kg jb

theorem boundedIndicator.complement (hf : boundedIndicator M x f N K) :
    boundedIndicator M x (monus one f) N K := by
  obtain ⟨g,hg,kg⟩ := hf.witness
  refine ⟨?_,g,hg.complement,kg⟩
  intro i _
  rw [inst2_monus,inst2_one]
  ipra_derive []
  exact Common.monus_le_self _ _

theorem boundedIndicator.congr (hf : boundedIndicator M x f N K)
    (eq : ∀ i, le i N ∈ theory M x → (inst2 f i (var 0) ≐ inst2 a i (var 0)) ∈ theory M x) :
    boundedIndicator M x a N K := by
  obtain ⟨g,hg,kg⟩ := hf.witness
  refine ⟨?_,g,?_,kg⟩
  · intro i hi
    exact ipra_fact [e := eq i hi,h := hf.bit i hi] => le_congr e (.eqRefl _) h
  · intro i hi
    have fit := ipra_fact [hi] => le_of_lt (a := i) hi
    ipra_derive [e := eq i fit,e' := eq (succ i) hi,h := hg i hi]
    exact le_congr (congrAdd (absd_congr e e') (.eqRefl _)) (.eqRefl _) h

theorem boundedIndicator.progressions (hf : boundedIndicator M x f N K)
    (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x)
    (endpt : le (q*L) N ∈ theory M x) :
    le (absd (sampledSum f q r L) (sampledSum f q s L)) K ∈ theory M x := by
  obtain ⟨g,hg,kg⟩ := hf.witness
  ipra_derive [total := hg.progressions hr hs endpt,kg]
  exact le_trans (le_add_right _ _) (le_trans total kg)

#print axioms boundedIndicator.mul
#print axioms boundedIndicator.complement
#print axioms boundedIndicator.congr
#print axioms boundedIndicator.progressions

end LeanProofs.IPRA.Analysis.RowVariation
