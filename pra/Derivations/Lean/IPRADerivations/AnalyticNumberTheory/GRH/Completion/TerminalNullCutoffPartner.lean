import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffGamma
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSchur

/-! Flatten the variables by site and local coordinate. At the partner
site the local coordinate stays fixed. A routed list still has zero
constant coefficients, including the case of an empty local range. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def routedIndex (c P i : PTm n) :=
  entry P (quo i c)*c + rem i c
ipra_subst routedIndex

private def routedBody : PTm 2 :=
  let x := var 1
  entry (fstT x) (routedIndex (fstT (sndT x)) (sndT (sndT x)) (var 0))

def routedSeries (X Q c P : PTm n) :=
  sequence routedBody (Q*c) (pairT X (pairT c P))
ipra_subst routedSeries

theorem routed_index_lt (c Q P B i : PTm n) (f : Γ ⊢[PRAAx] siteMap P B Q)
    (hi : Γ ⊢[PRAAx] lt i (Q*c)) : Γ ⊢[PRAAx] lt (routedIndex c P i) (Q*c) := by
  ipra_cases (zero_or_succ c) as [z,pos] with [f,hi]
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) ((congrMul (.eqRefl _) z).eqTrans (mul_zero _)) hi)
  have hs := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  exact Order.mul_add_lt_mul (site_map_at P B Q _ f hs).andE₁ (rem_lt i c (Common.one_le_of_pos pos))

theorem routed_at (X Q c P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (Q*c)) :
    Γ ⊢[PRAAx] entry (routedSeries X Q c P) i ≐ entry X (routedIndex c P i) := by
  refine (sequence_decode routedBody hi).eqTrans ?_
  ipra_eval [routedBody,subst_routedIndex,subst_entry]

theorem routed_constants (X Q c P B : PTm n) (f : Γ ⊢[PRAAx] siteMap P B Q)
    (hx : Γ ⊢[PRAAx] noConstants X (Q*c)) :
    Γ ⊢[PRAAx] noConstants (routedSeries X Q c P) (Q*c) := by
  unfold noConstants
  ipra_enter [hi] with [f,hx] using [subst_routedSeries,subst_siteMap,subst_noConstants,subst_scalarZero]
  have inside := routed_index_lt _ _ _ _ _ f hi
  exact (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr
    (routed_at (Syn.shift X) _ _ (Syn.shift P) _ hi) (.eqRefl zero)).eqTrans
      (no_constants_at _ _ _ hx inside)

#print axioms routed_index_lt
#print axioms routed_at
#print axioms routed_constants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
