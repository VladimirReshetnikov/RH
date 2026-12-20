import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableAdjustments

/-! Only a basis code needs to be chosen in the model. Its coordinate action and all the entry prices are then determined. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeRecurrence (residual check)
open TerminalLatticeSample (fixed)
open Primes (prime)
open TerminalIndexSplit (directPos directNeg)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {M : PRAModel} {x : M.V}

def single (Ω : Set (Fm PTm 1)) (p a b A m : PTm 1) :=
  ∃ B : PTm 1, nonzero (determinant B m) ∈ Ω ∧ prices Ω p a b (action A B m) m

theorem single_iff (gen : Generated M x) (p a b A m : PTm 1) (hp : prime p ∈ theory M x) :
    adapted (theory M x) p a b A m ↔ single (theory M x) p a b A m := by
  rw [← adapted_iff gen,charts,ex_iff gen]
  simp only [subst_chart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine exists_congr fun B => ?_
  have w : chart p a b A B m ∈ theory M x ↔ fits p a b A B m ∈ theory M x :=
    iff_def.mpr (of_derivation (ipra_uses [hp]) (canonical_iff p a b A B m Prf.hyp0))
  rw [w,← prices_iff]
  exact Iff.rfl

variable (s : SourceData) (P τ h k r : PTm 1) (d : TerminalTraceGram.Data 1) (L : PTm 1)

def changes (Ω : Set (Fm PTm 1)) :=
  let f := fixed d L r
  ∀ p : PTm 1, residual s P τ h k r d L Ω p → check s τ h r f p ∉ Ω →
    let a := directPos s τ h r p (var 0)
    let b := directNeg s r p (var 0)
    ¬ prices Ω p a b (f.A r) d.degree → single Ω p a b (f.A r) d.degree

theorem changes_iff (gen : Generated M x) :
    adjustments s P τ h k r d L (theory M x) ↔ changes s P τ h k r d L (theory M x) := by
  refine forall_congr' fun p => imp_congr_right fun need => imp_congr_right fun _ => ?_
  exact imp_congr_right fun _ => single_iff gen p _ _ _ _ need.1.2.1

#print axioms single_iff
#print axioms changes_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
