import IPRADerivations.Algebra.FiniteSeries.WordTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPacked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSourceFrequency

/-! Read a graded list at the address left after subtracting a prefactor monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector
open private eqb_offset from IPRADerivations.Algebra.FiniteSeries.WordIndicator

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_list_at (d U q F P V h v t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] lt t (wordLength d U))
    (hv : Γ ⊢[PRAAx] le v t) :
    Γ ⊢[PRAAx] entry (degreeList d U q F P V h) (monus t v) ≐
      scalarVector q F (gradedFrequency d U P h v t) V := by
  have hr := lt_of_le_of_lt (Common.monus_le_self t v) ht
  refine eval_count_at _ _ hitBody _ _ _ _ _ _ (hitData d U P h v t) _ hq hr (scale_by_zero _ _ _) ?_
  ipra_enter [_hi] with [hv] using [subst_listData,subst_hitData]
  refine .andI (list_vector_at _ _ _ _ _ _ _ _) ?_
  refine (hit_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [degree_address_at] using [subst_eqb]
  exact (Common.congrEqb (.eqRefl _) (eq_add_of_le hv)).eqTrans (eqb_offset _ _ _)

theorem no_hit_before (d U P h v t : PTm n) (hv : Γ ⊢[PRAAx] lt t v) :
    Γ ⊢[PRAAx] gradedFrequency d U P h v t ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hi] with [hv] using [subst_hitData]
  refine (hit_at _ _ _ _ _ _ _).eqTrans (eqb_of_ne ?_)
  exact .impI (le_lt_absurd _ (le_congr (.eqRefl _) .hyp0 (le_add_right _ _)) hv.wk)

/-- A hit forces the prefactor and source degrees to add to d. -/
theorem no_hit_off_degree (d U P h z k j : PTm n)
    (pure : Γ ⊢[PRAAx] homogeneous d U P h)
    (wz : Γ ⊢[PRAAx] word d U z k) (wj : Γ ⊢[PRAAx] word d U j d)
    (bad : Γ ⊢[PRAAx] neg (h+k ≐ d)) :
    Γ ⊢[PRAAx] gradedFrequency d U P h (FiniteSeries.wordIndex d U z k)
      (FiniteSeries.wordIndex d U j d) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [pure,wz,wj,bad] using [subst_count,subst_homogeneous,subst_hitData,
    subst_wordIndex,subst_word]
  refine (hit_at _ _ _ _ _ _ _).eqTrans (eqb_of_ne ?_)
  have w := word_at _ _ _ _ _ pure hi
  ipra_enter [hit] with [wz,w,wj,bad]
  exact bad.impE ((add_comm _ _).eqTrans
    (word_index_hit_degree _ _ _ _ _ _ _ _ wz w wj (le_refl _) hit))

#print axioms shifted_list_at
#print axioms no_hit_before
#print axioms no_hit_off_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
