import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetDegree

/-! For an arbitrary list of mixed factors, the total degree test
can be done using just the chosen edge exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
local notation "ctx" => TerminalRateAccount.item

open TerminalFillingKronecker (totalDegree labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sizes (p E F k : PTm 1) :=
  sequence (pw (Syn.shift p) (entry (Syn.shift E) (entry (Syn.shift F) (var 0))) + one) k (var 0)

theorem size_at {Δ : List (Fm PTm 1)} (p E F k j : PTm 1) (hj : Δ ⊢[PRAAx] lt j k) :
    Δ ⊢[PRAAx] entry (sizes p E F k) j ≐ pw p (entry E (entry F j)) + one := by
  refine (sequence_decode _ hj).eqTrans ?_
  simp only [inst2,PTm.subst_add,pw,subst_ap2,subst_entry,sample_read_shift,
    Syn.subst_var,Matrix.cons_val_zero,one,PTm.subst_succ,PTm.subst_zero]
  exact .eqRefl _

variable {M : PRAModel} {v : M.V} (a : FamilyNetwork 1)

theorem mixed_extent (gen : Generated M v) (b F T X k : PTm 1)
    (perm : a.permutation ∈ theory M v) (hf : labelRange F k a.r ∈ theory M v)
    (cells : ∀ j : PTm 1, lt j k ∈ theory M v →
      let z := entry T j
      lt (dirSite z) a.Q ∈ theory M v ∧ lt (succ (partnerHeight z)) b ∈ theory M v ∧
      lt (partnerIndex z) (succ (partnerHeight z)) ∈ theory M v ∧ lt (dirRow z) b ∈ theory M v ∧
      placed b (entry X j) a.N (theory M v) ∧
      (outerDegree (entry X j) a.N ≐ pw a.p (entry a.edges (entry F j))) ∈ theory M v) :
    (totalDegree (ledger (mixedSlots a b F T X) (slotCount a.Q b) (var 0) k) (slotCount a.Q b) ≐
      totalDegree (sizes a.p a.edges F k) k) ∈ theory M v := by
  refine ledger_matches gen _ _ _ _ _ ?_
  intro j hj
  obtain ⟨hs,hg,hk,hi,active,degree⟩ := cells j hj
  have z := prepend perm (prepend hs (prepend hf (prepend hj
    (by simp [Uses] : Uses (theory M v) []))))
  have ht := close (maximal M v) z (both_ends a _ _ (ctx z 0) (ctx z 1)
    (label_at _ _ _ _ (ctx z 2) (ctx z 3))).andE₁
  have d := mixed_degree gen _ _ _ _ _ _ _ _ _ hs ht hi hg hk active
  have u := prepend d (prepend degree z)
  rw [slots_at]
  exact close (maximal M v) u ((ctx u 0).eqTrans
    ((congrAdd (ctx u 1) (.eqRefl _)).eqTrans (size_at _ _ _ _ _ (ctx u 5)).eqSymm))

#print axioms size_at
#print axioms mixed_extent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
