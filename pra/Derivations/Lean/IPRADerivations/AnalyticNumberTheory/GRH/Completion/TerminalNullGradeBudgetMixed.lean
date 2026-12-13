import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetTotal

/-! A common summation rule for the two parts of a fractional grade.
Apply first to the directions in a column and then to all heights. -/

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


variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  fstT a * inst2 f (var 0) (sndT a) + fstT b * inst2 g (var 0) (sndT b)

def crossData (I L x y : PTm n) := pairT (pairT I x) (pairT L y)
ipra_subst crossData

theorem cross_at (f g : PTm 2) (I L x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody f g) i (crossData I L x y) ≐
      I * inst2 f i x + L * inst2 g i y := by
  ipra_eval [crossBody,crossData,subst_inst2]
  apply congrAdd
  · apply congrMul (.eqRefl _)
    refine congrInst2 f (.eqRefl _) ?_
    unfold crossData
    ipra_rw [fst_pair,snd_pair]
  · apply congrMul (.eqRefl _)
    refine congrInst2 g (.eqRefl _) ?_
    unfold crossData
    ipra_rw [snd_pair,snd_pair]

theorem cross_sum (f g : PTm 2) (I L x y k : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (crossBody f g)) k (crossData I L x y) ≐
      I * ap2 (sumF f) k x + L * ap2 (sumF g) k y := by
  ipra_sum_lin on k [_hi] using [subst_crossData]
  exact cross_at _ _ _ _ _ _ _

variable {M : PRAModel} {v : M.V}

theorem cross_bound (gen : Generated M v) (r f g : PTm 2) (N C u I L x y k : PTm 1)
    (h : ∀ i : PTm 1, lt i k ∈ theory M v →
      le (I * inst2 f i x + L * inst2 g i y)
        (TerminalJetChain.charge C (inst2 r i u) N) ∈ theory M v) :
    le (I * ap2 (sumF f) k x + L * ap2 (sumF g) k y)
      (TerminalJetChain.charge C (ledger r N u k) N) ∈ theory M v := by
  have d := ledger_in_model gen r (crossBody f g) N C u (crossData I L x y) k (by
    intro i hi
    have a := prepend (h i hi) (by simp [Uses] : Uses (theory M v) [])
    exact close (maximal M v) a (le_congr (cross_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (ctx a 0)))
  have a := prepend d (by simp [Uses] : Uses (theory M v) [])
  exact close (maximal M v) a (le_congr (cross_sum f g I L x y k) (.eqRefl _) (ctx a 0))

#print axioms cross_at
#print axioms cross_sum
#print axioms cross_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
