import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCongruence

/-! Termwise comparisons in a generated model suffice for signed sums,
including sums of nonstandard length. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)
open TerminalModelInstances (all_iff)
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

private theorem val_subst {k m : ℕ} (σ : Fin k → PTm m) (f : ZB) (j y : PTm k) :
    (f.val j y).subst σ = f.val (Syn.subst σ j) (Syn.subst σ y) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

private def termDiv (f g : ZB) {k : ℕ} (q i y z : PTm k) :=
  dvd q (zabs (f.val i y - g.val i z))
ipra_subst termDiv [dvd,subst_zabs,val_subst]

theorem sum_congruence_model (gen : Generated M x) (f g : ZB) (q N y z : PTm 1)
    (hq : le one q ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → dvd q (zabs (f.val i y-g.val i z)) ∈ theory M x) :
    dvd q (zabs (f.sum N y-g.sum N z)) ∈ theory M x := by
  have all : Fm.all (lt (var 0) (Syn.shift N) ⟶
      termDiv f g (Syn.shift q) (var 0) (Syn.shift y) (Syn.shift z)) ∈ theory M x := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_termDiv,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact h
  have use := prepend hq (prepend all (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (signed_sum_congruence f g q N y z (item use 0) (item use 1))

#print axioms sum_congruence_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
