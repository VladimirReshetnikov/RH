import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathRange

/-! A raw matrix column is constant one, a coefficient of the prefactor,
a coupling weight, or a gamma coefficient. A single source index works
at every evaluation point. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarOne)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def atomSource (Ω : Set (Fm PTm 1)) (W : PTm 2) (N : PTm 1) (A B : PTm 2) (m : PTm 1)
    (f : PTm 3) (q : PTm 1) : Prop :=
  (∀ d, (inst3 f d q (var 0) ≐ scalarOne) ∈ Ω) ∨
  (∃ b, lt b (succ N) ∈ Ω ∧ ∀ d, (inst3 f d q (var 0) ≐ entry (inst2 W d (var 0)) b) ∈ Ω) ∨
  (∃ b, lt b m ∈ Ω ∧ ∀ d, (inst3 f d q (var 0) ≐ entry (inst2 B d (var 0)) b) ∈ Ω) ∨
  (∃ b z, lt b m ∈ Ω ∧ lt z (succ N) ∈ Ω ∧ ∀ d,
    (inst3 f d q (var 0) ≐ entry (entry (inst2 A d (var 0)) b) z) ∈ Ω)

theorem jump_source (W : PTm 2) (N : PTm 1) (A B : PTm 2) (m : PTm 1)
    (f : PTm 3) (q b R w K k L h : PTm 1)
    (eq : ∀ d, (inst3 f d q (var 0) ≐
      jumpFactor (entry (inst2 A d (var 0)) b) R w K k (entry (inst2 B d (var 0)) b) L h) ∈ theory M x)
    (hb : lt b m ∈ theory M x) (hk : le K L ∈ theory M x) (hh : lt h (succ L) ∈ theory M x)
    (hz : lt h K ∈ theory M x → lt (routeDegree R w K k h) (succ N) ∈ theory M x) :
    atomSource (theory M x) W N A B m f q := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have test : lt h K ∈ theory M x ∨ le K h ∈ theory M x := close (maximal M x) nil (lt_or_le h K)
  rcases test with live | after
  · refine Or.inr (Or.inr (Or.inr ⟨b,_,hb,hz live,?_⟩))
    intro d
    have use := prepend (eq d) (prepend live (prepend hk nil))
    exact close (maximal M x) use ((item use 0).eqTrans
      (jump_factor_live _ _ _ _ _ _ _ _ (item use 1) (item use 2)))
  have edge : lt h L ∈ theory M x ∨ le L h ∈ theory M x := close (maximal M x) nil (lt_or_le h L)
  rcases edge with low | last
  · left
    intro d
    have use := prepend (eq d) (prepend after (prepend low nil))
    exact close (maximal M x) use ((item use 0).eqTrans
      (jump_factor_pad _ _ _ _ _ _ _ _ (item use 1) (item use 2)))
  refine Or.inr (Or.inr (Or.inl ⟨b,hb,?_⟩))
  intro d
  have use := prepend (eq d) (prepend hh (prepend last nil))
  apply close (maximal M x) use
  have e := le_antisymm (Common.le_of_lt_succ (item use 1)) (item use 2)
  refine (item use 0).eqTrans ?_
  ipra_rw [e] using [subst_jumpFactor]
  exact jump_factor_weight _ _ _ _ _ _ _

#print axioms jump_source

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
