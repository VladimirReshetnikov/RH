import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Search

/-! For two ordered radix words, search for the first coordinate with a
strict increase. If the search fails, summing the opposite inequalities
with the place weights contradicts the order of the two codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code cB evT entry_dB cB_at dg_lt curry_ev)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tuple_digit_bound (B w s : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lt (digit B w s) B :=
  dg_lt (Common.pos_of_one_le hB) s w

theorem tuple_digit_weight (B w s : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inst2 (cB evT) s (pairT B (pairT B w)) ≐ digit B w s * pw B s :=
  (cB_at evT s B (pairT B w)).eqTrans
    (congrMul (entry_dB (Common.pos_of_one_le hB) s w) (.eqRefl _))

def tupleDifference (B w v s : PTm n) : PTm n := monus (succ (digit B w s)) (digit B v s)
ipra_subst tupleDifference

def tupleProbe : PTm 2 :=
  tupleDifference (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def tupleWitness (B Q w v : PTm n) : PTm n := Search.mu tupleProbe Q (pairT B (pairT w v))
ipra_subst tupleWitness [Search.mu]

private theorem tuple_probe_at (B w v s : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleProbe s (pairT B (pairT w v)) ≐ tupleDifference B w v s := by
  ipra_eval [tupleProbe,subst_tupleDifference]

theorem tuple_witness_before (B Q w v s : PTm n) (h : Γ ⊢[PRAAx] lt s (tupleWitness B Q w v)) :
    Γ ⊢[PRAAx] le (digit B v s) (digit B w s) := by
  have no := Search.search_minimal (f := tupleProbe) (N := Q) (x := pairT B (pairT w v)) h
  ipra_cases (lt_or_le (digit B w s) (digit B v s)) as [h₁,h₂] with [no]
  · exact .botE _ (no.impE ((tuple_probe_at _ _ _ _).eqTrans h₁))
  · exact h₂

private theorem tuple_sentinel_le (B Q w v : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] lt w v) (hv : Γ ⊢[PRAAx] lt v (pw B Q))
    (ge : Γ ⊢[PRAAx] le Q (tupleWitness B Q w v)) : Γ ⊢[PRAAx] le v w := by
  have pos := Common.pos_of_one_le hB
  refine le_congr (curry_ev pos hv) (curry_ev pos (lt_of_le_of_lt (le_of_lt hw) hv)) ?_
  refine sum_le_params (cB evT) (cB evT) (pairT B (pairT B v)) (pairT B (pairT B w)) Q ?_
  ipra_enter [hs] with [hB,ge] using [subst_pairT,subst_tupleWitness]
  have c := tuple_witness_before _ _ _ _ _ (lt_of_lt_of_le hs ge)
  exact le_congr (tuple_digit_weight _ _ _ hB).eqSymm (tuple_digit_weight _ _ _ hB).eqSymm
    (mul_le_mul_right _ c)

theorem tuple_digit_order (B Q w v : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] lt w v) (hv : Γ ⊢[PRAAx] lt v (pw B Q)) :
    Γ ⊢[PRAAx] lt (tupleWitness B Q w v) Q ⋏
      lt (digit B w (tupleWitness B Q w v)) (digit B v (tupleWitness B Q w v)) := by
  ipra_cases (lt_or_le (tupleWitness B Q w v) Q) as [found,ge] with [hB,hw,hv]
  · have hit := (Search.search_spec (f := tupleProbe) Q zero
      (pairT B (pairT w v))).andE₂.andE₁.impE found
    exact .andI found ((tuple_probe_at _ _ _ _).eqSymm.eqTrans hit)
  · exact lt_irrefl w _ (lt_of_lt_of_le hw (tuple_sentinel_le _ _ _ _ hB hw hv ge))

#print axioms tuple_digit_bound
#print axioms tuple_digit_weight
#print axioms tuple_witness_before
#print axioms tuple_digit_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
