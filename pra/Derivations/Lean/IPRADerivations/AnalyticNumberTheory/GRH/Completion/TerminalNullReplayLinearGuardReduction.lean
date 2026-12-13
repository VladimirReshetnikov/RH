import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTwist

/-! Compute a weighted sum at full precision and read its residue at a divisor of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthCarryDivisibility (product_rem_zero_of_divisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_reduction (w f : PTm 2) (q b c F J x l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] q ≐ b*c) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (entry (weightedVector w f q F J x) l) b ≐
      entry (weightedVector w f b F J x) l :=
  (congrAp2 remF (weighted_vector_at _ _ _ _ _ _ _ hl) (.eqRefl b)).eqTrans
    ((rem_of_multiple_precision _ _ _ _ hq hb e).eqTrans (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)

theorem weighted_divisible (w f : PTm 2) (q b c F J x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] q ≐ b*c)
    (z : Γ ⊢[PRAAx] weightedVector w f b F J x ≐ sequence zero F zero) :
    Γ ⊢[PRAAx] divisibleResidueRow q F b (weightedVector w f q F J x) := by
  unfold divisibleResidueRow
  ipra_enter [hl] with [hq,hb,e,z] using [subst_weightedVector,subst_sequence,subst_entry]
  refine .andI (lt_congr (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm (.eqRefl _) (rem_lt _ _ hq)) ?_
  refine (weighted_reduction w f _ _ _ _ _ _ _ hq hb e hl).eqTrans ?_
  refine (entry_congr z (.eqRefl _)).eqTrans ((sequence_decode zero hl).eqTrans ?_)
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms weighted_reduction
#print axioms weighted_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
