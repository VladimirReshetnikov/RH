import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth

/-! A nonzero scalar class has a source occurrence, so its
selected coordinates can be replayed. Empty classes require no witness. -/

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

theorem used_key (g : Generated M x) (A T k : PTm 1)
    (nz : neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x) :
    ∃ i : PTm 1, lt i T ∈ theory M x ∧ (recordKey (entry A i) ≐ k) ∈ theory M x := by
  by_contra none
  have h : Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (recordKey (entry (Syn.shift A) (var 0)) ≐ Syn.shift k)) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_neg,Fm.subst_eq,subst_lt,subst_recordKey,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro i hi eq
    exact none ⟨i,hi,eq⟩
  have ctx := prepend h (by simp [Uses] : Uses (theory M x) [])
  exact nz (close (maximal M x) ctx (unused_key _ _ _ (item ctx 0)))

theorem collected_replay (g : Generated M x) (D I P A T k : PTm 1)
    (hk : lt k (keyCount A T) ∈ theory M x)
    (slots : ∀ i : PTm 1, lt i T ∈ theory M x → a.replaySlots D I (theory M x) P (entry A i)) :
    a.replaySlots D I (theory M x) P (entry (collectedTable A T) k) := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split : (collectedScalar A T k ≐ scalarZero) ∈ theory M x ∨
      neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x :=
    close (maximal M x) nil (eq_or_ne (collectedScalar A T k) scalarZero)
  rcases split with zero|nz
  · have ctx := prepend hk (prepend zero nil)
    exact a.replay_empty _ _ _ _ (close (maximal M x) ctx
      ((collected_at A T k (item ctx 0)).eqTrans (collected_zero _ _ _ (item ctx 1))))
  obtain ⟨i,hi,e⟩ := used_key g A T k nz
  have ctx := prepend hk (prepend nz (prepend e nil))
  have u := close (maximal M x) ctx
    ((collected_at A T k (item ctx 0)).eqTrans (collected_nonzero _ _ _ (item ctx 1)))
  refine a.replay_reweight _ _ _ _ _ _ u ?_
  exact a.replay_reweight D I P k (entry A i) scalarZero
    (close (maximal M x) ctx (item ctx 2).eqSymm) (slots i hi)

#print axioms used_key
#print axioms collected_replay

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
