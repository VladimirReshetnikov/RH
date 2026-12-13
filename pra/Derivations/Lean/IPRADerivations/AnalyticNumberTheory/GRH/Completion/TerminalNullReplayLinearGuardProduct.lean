import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardReduction

/-! A common lifted multiplier preserves vanishing of a weighted sum at a lower precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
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

theorem product_divisible (p F S H A B k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (succ H))
    (hl : Γ ⊢[PRAAx] lt l F)
    (z : Γ ⊢[PRAAx] divisibleResidueRow (pw p (succ H)) F (pw p k) B) :
    Γ ⊢[PRAAx] rem (entry (liftMul p F S H A B) l) (pw p k) ≐ zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := (congrAp2 powF (eq_add_of_le hk) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have h := lift_fields (Γ := Γ) p F S H
  dsimp only [liftMul]
  ipra_rw [h.andE₁,h.andE₂] using [subst_entry,HeckeColengthResidueAlgebra.subst_productVector]
  exact product_rem_zero_of_divisible _ _ _ _ _ _ _ _ (pw_one_le pos _) (pw_one_le pos _) e hl z

theorem weighted_product (w f g : PTm 2) (p F S H A J x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (succ H))
    (prod : Γ ⊢[PRAAx] liftMul p F S H A (weightedVector w f (pw p (succ H)) F J x) ≐
        weightedVector w g (pw p (succ H)) F J x)
    (z : Γ ⊢[PRAAx] weightedVector w f (pw p k) F J x ≐ sequence zero F zero) :
    Γ ⊢[PRAAx] weightedVector w g (pw p k) F J x ≐ sequence zero F zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := (congrAp2 powF (eq_add_of_le hk) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have hi := pw_one_le pos (succ H)
  have lo := pw_one_le pos k
  have div := weighted_divisible w f _ _ _ _ _ _ hi lo e z
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hk,hi,lo,e,div,prod] using [Fermat.subst_prime,subst_weightedVector,
    subst_sequence,subst_divisibleResidueRow,subst_liftMul]
  refine (weighted_reduction w g _ _ _ _ _ _ _ hi lo e hl).eqSymm.eqTrans ?_
  refine (congrAp2 remF (entry_congr prod.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (product_divisible _ _ _ _ _ _ _ _ hp hk hl div).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms product_divisible
#print axioms weighted_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
