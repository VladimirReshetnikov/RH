import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearSampleRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDrop

/-! One extra digit suffices to compare the source and twisted slot samples at the chosen point. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalModelNumerals (Generated)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_slot_rows {M : PRAModel} {x : M.V} (p k : PTm 1) (B : PTm 3) (X : PTm 2)
    (l N J z : PTm 1) (hp : prime p ∈ theory M x)
    (rows : VectorGrid.slotRows (theory M x) B X l N J (pw p (succ k)) z) :
    VectorGrid.slotRows (theory M x) B X l N J (pw p k) z := by
  intro i hi
  have ctx := prepend hp (prepend (rows i hi) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (VectorGrid.lower (Common.pos_of_two_le (item ctx 0).andE₁)
    (le_succ_self k) (item ctx 1))

theorem drop_match {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (P b l S V r : PTm 1) (A : PTm 2) (s : PTm 1) (B : PTm 3) (X : PTm 2) (J c z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (rows : VectorGrid.slotRows (theory M x) B X l (slotTerms b S V r) J (pw a.p (succ (succ P))) z)
    (eq : (entry (VectorGrid.sourceValue a P b A s (traceHeightSum V r r) c J z) l ≐
      rem (entry (VectorGrid.slotValue a (succ P) b S V r X) l) (pw a.p (succ P))) ∈ theory M x) :
    VectorGrid.pointMatch a (theory M x) P b l S V r A s B J c z := by
  refine ⟨X,lower_slot_rows a.p (succ P) B X l (slotTerms b S V r) J z hp rows,?_⟩
  have ctx := prepend hp (prepend hl (prepend eq (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  refine (item ctx 2).eqTrans ?_
  exact (combine_step a.p (succ P) a.degree (slotTerms b S V r) (slotScalar b S V r) X l
    (item ctx 0) (item ctx 1)).eqSymm

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def twistComparison (Ω : Set (Fm PTm 1)) (k P b S V r : PTm 1) (A : PTm 2)
    (s Y R U J c : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let B := twist a.p a.degree a.S (succ P) Y (substitution a (succ P) b d R U)
  ∀ l : PTm 1, lt l a.degree ∈ Ω →
    let z := VectorGrid.point a k P b l S V r A s B J c
    (entry (VectorGrid.sourceValue a P b A s d c J z) l ≐
      rem (entry (twistedSlots a (succ P) b S V r Y R U z) l) (pw a.p (succ P))) ∈ Ω

theorem twist_vector_tests (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (k P b S V r : PTm 1) (A : PTm 2) (s Y R U J c : PTm 1)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (leP : le k (succ P) ∈ theory M x)
    (eq : twistComparison a (theory M x) k P b S V r A s Y R U J c) :
    VectorGrid.tests a (theory M x) k P b S V r A s
      (twist a.p a.degree a.S (succ P) Y
        (substitution a (succ P) b (traceHeightSum V r r) R U)) J c := by
  intro l hl
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let B := twist a.p a.degree a.S (succ P) Y (substitution a (succ P) b d R U)
  let z := VectorGrid.point a k P b l S V r A s B J c
  let X := twisted a.p a.degree a.S (succ P) Y (imagesAt a (succ P) b R d U z)
  refine VectorGrid.comparison_of_match a g k P b l S V r A s B J c hp hl leP ?_
  have rows := twist_slot_rows a.p a.degree a.S (succ P) Y R d U N (slotTerms b S V r) J l z hp hl wide
  exact drop_match a P b l S V r A s B X J c z hp hl rows (eq l hl)

#print axioms lower_slot_rows
#print axioms drop_match
#print axioms twist_vector_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
