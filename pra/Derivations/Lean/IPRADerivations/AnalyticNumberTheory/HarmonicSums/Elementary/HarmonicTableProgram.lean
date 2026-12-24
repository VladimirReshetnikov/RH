import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableMask
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLastCell

/-! # A single program for all stages of a harmonic sieve

The test reads the position and a tuple of row, column, stage and
parameter. Changing the weights leaves the selected positions intact. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (weights)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq identityMat)
open RationalSumTable (tests data matrices masked terms cell_sum)

def tableTest (M : PRAModel) (x : M.V) (test : PTm 2) (r N J : PTm 1)
    (P : PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop) : Prop :=
  ∀ t, le t J ∈ theory M x → ∀ i j l,
    lt i r ∈ theory M x → lt j r ∈ theory M x → lt l N ∈ theory M x →
      tests M x (P t i j l) (inst2 test l (data i j t (var 0)))

def lastMask (M : PRAModel) (x : M.V) (u : PTm 2) (r N : PTm 1)
    (P : PTm 1 → PTm 1 → PTm 1 → Prop) : Prop :=
  ∃ k, lt k N ∈ theory M x ∧ (inst2 u k (var 0) ≐ one) ∈ theory M x ∧
    ∀ i j l, lt i r ∈ theory M x → lt j r ∈ theory M x → lt l N ∈ theory M x →
      (P i j l ↔ (l ≐ k) ∈ theory M x ∧ (i ≐ j) ∈ theory M x)

variable {M : PRAModel} {x : M.V} {test : PTm 2} {r N J t : PTm 1}
  {P : PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop}

theorem tableTest.cells (h : tableTest M x test r N J P)
    (u : PTm 2) (m V : PTm 1) (ht : le t J ∈ theory M x) :
    let B := masked test (weights m V u)
    maskedCells M x (inst2 (matrices B N r r) t (var 0)) r N m V u (terms B t) (P t) := by
  intro B i j hi hj
  refine ⟨?_,fun l hl => (h t ht i j l hi hj hl).pick_term _⟩
  exact ipra_fact [hi,hj] => rationalEq_of_eq (cell_sum B t N hi hj)

theorem tableTest.terminal (h : tableTest M x test r N J P)
    {u : PTm 2} (m V : PTm 1) (last : lastMask M x u r N (P J)) :
    let B := masked test (weights m V u)
    matEq (inst2 (matrices B N r r) J (var 0)) (identityMat r) r r ∈ theory M x := by
  obtain ⟨k,hk,unit,hit⟩ := last
  exact (h.cells u m V (by ipra_derive []; exact le_refl J)).identity hk unit hit

#print axioms tableTest.cells
#print axioms tableTest.terminal

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
