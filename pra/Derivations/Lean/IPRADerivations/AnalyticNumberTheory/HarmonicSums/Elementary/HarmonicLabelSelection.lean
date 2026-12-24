import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableLabel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicTableProgram

/-! # A bounded label action with a stopping stage for each row

Zero marks padding. A row whose first divisor has index t stops at
stage t + 1. The unit survives the last stage and fixes every label. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalSumTable (labelTest label_test)

def liveLabel (M : PRAModel) (x : M.V) (stop : PTm 2) (A : PTm 3) (t i j l : PTm 1) : Prop :=
  lt t (inst2 stop l (var 0)) ∈ theory M x ∧ (inst3 A l j (var 0) ≐ i) ∈ theory M x

theorem label_selection (M : PRAModel) (x : M.V) (stop : PTm 2) (A : PTm 3) (r N J : PTm 1) :
    tableTest M x (labelTest stop A) r N J (liveLabel M x stop A) :=
  fun t _ i j l _ _ _ => label_test M x stop A t i j l

structure unitRow (M : PRAModel) (x : M.V) (u stop : PTm 2) (A : PTm 3) (r N J k : PTm 1) : Prop where
  index : lt k N ∈ theory M x
  size : (inst2 u k (var 0) ≐ one) ∈ theory M x
  survivor : ∀ l, lt l N ∈ theory M x →
    (lt J (inst2 stop l (var 0)) ∈ theory M x ↔ (l ≐ k) ∈ theory M x)
  fixes : ∀ j, lt j r ∈ theory M x → (inst3 A k j (var 0) ≐ j) ∈ theory M x

theorem unitRow.last {M : PRAModel} {x : M.V} {u stop : PTm 2} {A : PTm 3} {r N J k : PTm 1}
    (h : unitRow M x u stop A r N J k) :
    lastMask M x u r N (liveLabel M x stop A J) := by
  refine ⟨k,h.index,h.size,?_⟩
  intro i j l _ hj hl
  have acts (e : (l ≐ k) ∈ theory M x) : (inst3 A l j (var 0) ≐ j) ∈ theory M x := by
    ipra_derive [e,fixed := h.fixes j hj]
    exact (congrInst3 A e (.eqRefl _) (.eqRefl _)).eqTrans fixed
  constructor
  · rintro ⟨live,label⟩
    have e := (h.survivor l hl).mp live
    exact ⟨e,ipra_fact [label,hj' := acts e] => label.eqSymm.eqTrans hj'⟩
  · rintro ⟨e,same⟩
    exact ⟨(h.survivor l hl).mpr e,ipra_fact [same,hj' := acts e] => hj'.eqTrans same.eqSymm⟩

#print axioms label_selection
#print axioms unitRow.last

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
