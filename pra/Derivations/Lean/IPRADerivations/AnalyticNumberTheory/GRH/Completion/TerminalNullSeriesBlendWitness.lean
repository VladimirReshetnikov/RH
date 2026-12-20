import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! A nonzero scalar class has a source occurrence, so its
selected coordinates can be replayed. Empty classes require no witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalDeterminantPrimeIntegral (integral)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem used_key (A T k : PTm 1)
    (nz : neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x) :
    ∃ i : PTm 1, lt i T ∈ theory M x ∧ (recordKey (entry A i) ≐ k) ∈ theory M x := by
  by_contra none
  have h : Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (recordKey (entry (Syn.shift A) (var 0)) ≐ Syn.shift k)) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ T).mpr ?_
    · exact ⟨trivial,trivial⟩
    simp only [subst_neg,Fm.subst_eq,subst_recordKey,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro i hi eq
    exact none ⟨i,hi,eq⟩
  exact nz (of_derivation (ipra_uses [h]) (unused_key _ _ _ Prf.hyp0))

/-- A nonzero class supplies a common witness for replay and the integral test. -/
theorem collected_scalar_cases (A T k : PTm 1) :
    (collectedScalar A T k ≐ scalarZero) ∈ theory M x ∨
      neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x ∧
      ∃ i : PTm 1, lt i T ∈ theory M x ∧ (recordKey (entry A i) ≐ k) ∈ theory M x := by
  have split : (collectedScalar A T k ≐ scalarZero) ∈ theory M x ∨
      neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (eq_or_ne (collectedScalar A T k) scalarZero)
  rcases split with zero|nz
  · exact .inl zero
  exact .inr ⟨nz, used_key A T k nz⟩

theorem collected_replay (D I P A T k : PTm 1)
    (hk : lt k (keyCount A T) ∈ theory M x)
    (slots : ∀ i : PTm 1, lt i T ∈ theory M x → a.replaySlots D I (theory M x) P (entry A i)) :
    a.replaySlots D I (theory M x) P (entry (collectedTable A T) k) := by
  rcases collected_scalar_cases (M := M) (x := x) A T k with zero|⟨nz, i, hi, e⟩
  · exact a.replay_empty _ _ _ _ (of_derivation (ipra_uses [hk, zero])
      ((collected_at A T k Prf.hyp0).eqTrans (collected_zero _ _ _ Prf.hyp1)))
  have u := of_derivation (ipra_uses [hk, nz])
    ((collected_at A T k Prf.hyp0).eqTrans (collected_nonzero _ _ _ Prf.hyp1))
  refine a.replay_reweight _ _ _ _ _ _ u ?_
  exact a.replay_reweight D I P k (entry A i) scalarZero
    (of_derivation (ipra_uses [e]) Prf.hyp0.eqSymm) (slots i hi)

#print axioms used_key
#print axioms collected_scalar_cases
#print axioms collected_replay

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
