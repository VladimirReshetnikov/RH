import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTuplePaddingRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotTarget

/-! Padding preserves the original target order and the signed residue on
valid words. Conversely a surviving signed residue at any precision forces
each local digit into the corresponding family. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open RationalPrimeValuation (nonzero)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleWeights (p H u Q D X R : PTm n) :=
  rowWeights p H u (padded Q D X R) (pw D Q)
ipra_subst tupleWeights [subst_rowWeights,subst_padded]

theorem padded_order (p u Q D X R w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw D Q))
    (fits : Γ ⊢[PRAAx] tupleFits Q D X w) :
    Γ ⊢[PRAAx] rowOrder p u (padded Q D X R) w ≐ rowOrder p u R w := by
  unfold rowOrder
  ipra_rw [padded_at Q D X R w hw fits] using [Foundations.GapDecision.subst_zabs,subst_numeratorOf]

theorem tuple_weights_at (p H u Q D X R w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q)) (fits : Γ ⊢[PRAAx] tupleFits Q D X w) :
    Γ ⊢[PRAAx] entry (tupleWeights p H u Q D X R) w ≐ entry (rowWeights p H u R (pw D Q)) w := by
  refine (row_weights_at _ _ _ _ _ _ hw).eqTrans (Prf.eqTrans ?_ (row_weights_at _ _ _ _ _ _ hw).eqSymm)
  ipra_rw [padded_at Q D X R w hw fits] using [subst_signedWeight,subst_numeratorOf]

theorem tuple_weights_live (p u Q D X R w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q)) (fits : Γ ⊢[PRAAx] tupleFits Q D X w)
    (h : Γ ⊢[PRAAx] nonzero (entry R w)) :
    let H := rowOrder p u R w
    Γ ⊢[PRAAx] neg (rem (entry (tupleWeights p H u Q D X R) w) (pw p (succ H)) ≐ zero) := by
  intro H
  exact Order.ne_zero_congr
    (congrAp2 remF (tuple_weights_at p H u Q D X R w hw fits).eqSymm (.eqRefl _))
    (row_weights_live p u R (pw D Q) w hp hw h)

theorem tuple_weights_invalid (p H u Q D X R w s : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (bad : Γ ⊢[PRAAx] le (tupleFamily X s).size (digit D w s)) :
    Γ ⊢[PRAAx] entry (tupleWeights p H u Q D X R) w ≐ zero := by
  refine (row_weights_at p H u (padded Q D X R) (pw D Q) w hw).eqTrans ?_
  have z := (congrFst (padded_invalid Q D X R w s hw hs bad)).eqTrans (fst_pair _ _)
  dsimp only [signedWeight,numeratorOf]
  ipra_rw [z,fst_pair,snd_pair]
  ipra_ring

theorem tuple_weights_digit (p H u Q D X R w s : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q))
    (live : Γ ⊢[PRAAx] neg (rem (entry (tupleWeights p H u Q D X R) w) (pw p (succ H)) ≐ zero))
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (digit D w s) (tupleFamily X s).size := by
  ipra_cases (lt_or_le (digit D w s) (tupleFamily X s).size) as [ok,bad] with [hw,hs,live]
  · exact ok
  · have z := tuple_weights_invalid p H u Q D X R w s hw hs bad
    exact .botE _ (live.impE ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)))

#print axioms padded_order
#print axioms tuple_weights_at
#print axioms tuple_weights_live
#print axioms tuple_weights_invalid
#print axioms tuple_weights_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
