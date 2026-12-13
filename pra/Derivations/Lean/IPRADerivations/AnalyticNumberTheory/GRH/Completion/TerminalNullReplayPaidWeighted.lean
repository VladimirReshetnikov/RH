import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayPaidFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayPaidReduction

/-! A scalar supplied by the multiplier can pay for vanishing of a weighted row even when the row has a separate multiplicity. -/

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

open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

theorem paid_weighted (w f g : PTm 2) (p F S H A c m J x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hk : Γ ⊢[PRAAx] le k (succ H))
    (prod : Γ ⊢[PRAAx] liftMul p F S H (scalarVector (pw p (succ H)) F c A)
      (weightedVector w f (pw p (succ H)) F J x) ≐ weightedVector w g (pw p (succ H)) F J x)
    (z : Γ ⊢[PRAAx] scalarVector (pw p k) F c (scalarVector (pw p k) F m
      (weightedVector w f (pw p k) F J x)) ≐ sequence zero F zero) :
    Γ ⊢[PRAAx] scalarVector (pw p k) F m (weightedVector w g (pw p k) F J x) ≐ sequence zero F zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := (congrAp2 powF (eq_add_of_le hk) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have hi := pw_one_le pos (succ H)
  have lo := pw_one_le pos k
  have div := paid_divisible w f _ _ _ _ _ _ (c*m) hi lo e
    ((scalar_vector_multiply _ _ _ _ _ lo).eqSymm.eqTrans z)
  have eq := (scalar_congr (pw p (succ H)) F (.eqRefl m) prod.eqSymm).eqTrans
    (paid_product p F S H A (weightedVector w f (pw p (succ H)) F J x) c m hp hF)
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hk,hi,lo,e,div,eq] using [subst_prime,subst_weightedVector,
    subst_scalarVector,subst_sequence,subst_divisibleResidueRow,subst_liftMul]
  refine (paid_reduction w g _ _ _ _ _ _ _ _ hi lo e hl).eqSymm.eqTrans ?_
  refine (congrAp2 remF (entry_congr eq (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (product_divisible _ _ _ _ _ _ _ _ hp hk hl div).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms paid_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
