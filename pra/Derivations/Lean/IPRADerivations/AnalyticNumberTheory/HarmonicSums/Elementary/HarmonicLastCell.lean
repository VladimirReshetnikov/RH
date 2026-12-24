import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitTest
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleValue
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMaskedCells

/-! # When the only surviving row acts as the identity

A single term of size one, contributing on precisely the diagonal,
gives the terminal matrix for a sieve. Its index can be anywhere. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (weights_at factor_one damped_congr)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra (identityMat matEq identity_of_cells)
open RationalSumSingle (single_value)

theorem maskedCells.identity {M : PRAModel} {x : M.V} {S r N m V k : PTm 1}
    {u : PTm 2} {F : PTm 1 → PTm 1 → PTm 2} {P : PTm 1 → PTm 1 → PTm 1 → Prop}
    (cells : maskedCells M x S r N m V u F P)
    (hk : lt k N ∈ theory M x) (unit : (inst2 u k (var 0) ≐ one) ∈ theory M x)
    (last : ∀ i j l, lt i r ∈ theory M x → lt j r ∈ theory M x → lt l N ∈ theory M x →
      (P i j l ↔ (l ≐ k) ∈ theory M x ∧ (i ≐ j) ∈ theory M x)) :
    matEq S (identityMat r) r r ∈ theory M x := by
  apply identity_of_cells
  intro i j hi hj
  obtain ⟨read,data⟩ := cells i j hi hj
  have term := single_value (F := F i j) (y := var 0) hk fun l hl ne =>
    (data l hl).2 fun a => ne ((last i j l hi hj hl).mp a).1
  have entry := ipra_fact [read,term] => rationalEq_trans read term
  have value := data k hk
  rw [weights_at] at value
  constructor
  · intro eq
    have same : (k ≐ k) ∈ theory M x := by ipra_derive []; exact .eqRefl _
    ipra_derive [entry,unit,on := value.1 ((last i j k hi hj hk).mpr ⟨same,eq⟩)]
    exact rationalEq_trans entry (rationalEq_trans on (rationalEq_of_eq
      ((damped_congr m (pw two V) unit).eqTrans (factor_one m (pw two V)))))
  · intro ne
    have off := value.2 fun a => ne ((last i j k hi hj hk).mp a).2
    exact ipra_fact [entry,off] => rationalEq_trans entry off

#print axioms maskedCells.identity

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
