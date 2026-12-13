import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridReadings

/-! Use a table of lifted slot values in place of the polynomial rows at one point. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open VectorJet (samples)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def slotRows (Ω : Set (Fm PTm 1)) (B : PTm 3) (X : PTm 2) (l N J q z : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i N ∈ Ω →
    (rem (value (rowB (projection B l)) J (pairT i (var 0)) z) q ≐
      rem (entry (inst2 X i (var 0)) l) q) ∈ Ω

theorem sampled_slot (g : Generated M x) (w X : PTm 2) (B : PTm 3) (l F N J q z : PTm 1)
    (hq : le one q ∈ theory M x) (hl : lt l F ∈ theory M x)
    (h : slotRows (theory M x) B X l N J q z) :
    (rem (value (pB (kernel w (projection B l))) J (pairT N (var 0)) z) q ≐
      entry (weightedVector w X q F N (var 0)) l) ∈ theory M x := by
  have all : Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (value (rowB (projection B l)) (Syn.shift J) (pairT (var 0) (Syn.shift (var 0)))
        (Syn.shift z)) (Syn.shift q) ≐
      rem (entry (inst2 X (var 0) (Syn.shift (var 0))) (Syn.shift l)) (Syn.shift q)) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,rem,subst_ap2,subst_value,subst_pairT,
      subst_entry,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend hq (prepend hl (prepend all (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  have e := slot_fold w X B l F N J q (var 0) z (item ctx 0)
  rw [slot_inst] at e
  exact e (item ctx 1) (item ctx 2)

#print axioms sampled_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
