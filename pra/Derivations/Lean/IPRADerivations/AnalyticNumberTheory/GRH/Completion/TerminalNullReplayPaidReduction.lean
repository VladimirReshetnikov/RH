import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardReduction

/-! Reduce a scaled weighted vector to a divisor of the lift modulus. A zero lower row gives divisibility of the full row. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at
  weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueScalar (product_vector_scale_left scalar_vector_multiply)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paid_reduction (w f : PTm 2) (q b c F J x a l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] q ≐ b*c) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (entry (scalarVector q F a (weightedVector w f q F J x)) l) b ≐
      entry (scalarVector b F a (weightedVector w f b F J x)) l := by
  refine (congrAp2 remF (scalar_vector_at _ _ _ _ _ hl) (.eqRefl b)).eqTrans
    ((rem_of_multiple_precision _ _ _ _ hq hb e).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm))
  have pos := Common.pos_of_one_le hb
  exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos
    (weighted_reduction w f _ _ _ _ _ _ _ hq hb e hl).eqSymm).eqSymm

theorem paid_divisible (w f : PTm 2) (q b c F J x a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] q ≐ b*c)
    (z : Γ ⊢[PRAAx] scalarVector b F a (weightedVector w f b F J x) ≐ sequence zero F zero) :
    Γ ⊢[PRAAx] divisibleResidueRow q F b (scalarVector q F a (weightedVector w f q F J x)) := by
  unfold divisibleResidueRow
  ipra_enter [hl] with [hq,hb,e,z] using [subst_weightedVector,subst_scalarVector,subst_sequence,subst_entry]
  refine .andI (lt_congr (scalar_vector_at _ _ _ _ _ hl).eqSymm (.eqRefl _) (rem_lt _ _ hq)) ?_
  refine (paid_reduction w f _ _ _ _ _ _ _ _ hq hb e hl).eqTrans ?_
  refine (entry_congr z (.eqRefl _)).eqTrans ((sequence_decode zero hl).eqTrans ?_)
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms paid_reduction
#print axioms paid_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
