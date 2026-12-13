import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePilot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairInstances

/-! Read a matrix error estimate one cell at a time in a maximal extension. Both indices run over all terms below the internal size. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open GaussianRationalMetric (distanceBounded boundedSyntax qsub subst_distanceBounded)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_rowDistances)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalContext (Consistent all_of_instances)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Ω : Set (Fm PTm n)}

private def rowSyntax (A X m P Q i : PTm n) : BFm n :=
  .all m (boundedSyntax
    (qsub (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift X) (Syn.shift i) (var 0)))
    (Syn.shift P) (Syn.shift Q))

theorem distances_of_entries (max : Maximal Consistent Ω) (A X m P Q : PTm n)
    (e : ∀ i j : PTm n, lt i m ∈ Ω → lt j m ∈ Ω → distanceBounded (cell A i j) (cell X i j) P Q ∈ Ω) :
    entryDistances A X m P Q ∈ Ω := by
  refine all_of_instances (rowSyntax (Syn.shift A) (Syn.shift X) (Syn.shift m)
    (Syn.shift P) (Syn.shift Q) (var 0)) m max ?_
  intro i hi
  change (rowDistances (Syn.shift A) (Syn.shift X) (Syn.shift m) (Syn.shift P)
    (Syn.shift Q) (var 0)).subst (Syn.inst i) ∈ Ω
  simp only [subst_rowDistances,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine all_of_instances (boundedSyntax (qsub (cell (Syn.shift A) (Syn.shift i) (var 0))
    (cell (Syn.shift X) (Syn.shift i) (var 0))) (Syn.shift P) (Syn.shift Q)) m max ?_
  intro j hj
  change (distanceBounded (cell (Syn.shift A) (Syn.shift i) (var 0))
    (cell (Syn.shift X) (Syn.shift i) (var 0)) (Syn.shift P) (Syn.shift Q)).subst (Syn.inst j) ∈ Ω
  simpa only [subst_distanceBounded,subst_cell,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    using e i j hi hj

#print axioms distances_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
