import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReduce
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth

/-! Realize the selected factors only at nonzero template slots.
The integral test also applies only to the combined scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem template_member (D I P u b c : PTm 1)
    (hp : prime a.p ∈ theory M x) (read : (u ≐ templatePack b c) ∈ theory M x)
    (live : neg (c ≐ scalarZero) ∈ theory M x →
      integral a.p c ∈ theory M x ∧ a.replaySlots D I (theory M x) P b) :
    integral a.p (powerScalar u) ∈ theory M x ∧ a.replaySlots D I (theory M x) P u := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split : (c ≐ scalarZero) ∈ theory M x ∨ neg (c ≐ scalarZero) ∈ theory M x :=
    close (maximal M x) nil (eq_or_ne c scalarZero)
  rcases split with zero|nz
  · have ctx := prepend read (prepend zero (prepend hp nil))
    have e := (item ctx 0).eqTrans (template_zero b c (item ctx 1))
    refine ⟨?_,a.replay_empty D I P u (close (maximal M x) ctx e)⟩
    apply close (maximal M x) ctx
    ipra_rw [e] using [RationalDeterminantPrimeIntegral.subst_integral,subst_powerScalar]
    exact integral_congr _ (pack_scalar _ _ _ _ _ _) (TerminalJetExponential.zero_integral _ (item ctx 2))
  obtain ⟨int,slots⟩ := live nz
  have ctx := prepend read (prepend nz (prepend int nil))
  have h := (item ctx 0).eqTrans (template_live b c (item ctx 1))
  exact ⟨close (maximal M x) ctx (integral_congr _ (reweight_scalar _ _ _ h) (item ctx 2)),
    a.replay_reweight D I P u b c (close (maximal M x) ctx h) slots⟩

def templateReady (D I P : PTm 1) (Ω : Set (Fm PTm 1)) (f : PTm 3) (B r H t : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j H ∈ Ω → neg (columnScalar f r t j ≐ scalarZero) ∈ Ω →
    integral a.p (columnScalar f r t j) ∈ Ω ∧ a.replaySlots D I Ω P (entry B j)

theorem template_rows (D I P : PTm 1) (f : PTm 3) (B r H t : PTm 1)
    (hp : prime a.p ∈ theory M x) (live : a.templateReady D I P (theory M x) f B r H t) :
    a.powerRows D I (theory M x) P (templateTable f B r H t) H := by
  intro j hj
  have ctx := prepend hj (by simp [Uses] : Uses (theory M x) [])
  exact a.template_member D I P _ _ _ hp (close (maximal M x) ctx
    (template_at f B r H t j (item ctx 0))) (live j hj)

#print axioms template_member
#print axioms template_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
