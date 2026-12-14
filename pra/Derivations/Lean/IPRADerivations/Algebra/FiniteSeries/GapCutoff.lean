import IPRADerivations.Algebra.FiniteSeries.GapSeries
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # Truncating the Frobenius index in a series of gaps

If A has order at least a, a whole row at j vanishes once a p^j
reaches the precision. Neither the list of gaps nor their coefficients
affect the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_cut_at (d U p T : PTm n) (h : Γ ⊢[PRAAx] lt d (pw p T)) :
    Γ ⊢[PRAAx] le (wordLength d U) (wordBlock d U * pw p T) :=
  mul_le_mul_left _ h

variable [Coefficients]

theorem jet_sum_vanish_zero (f : PTm 2) (q F N m x : PTm n)
    (h : Γ ⊢[PRAAx] jetVanish q F N (jetSum f q F N m x) N) :
    Γ ⊢[PRAAx] jetSum f q F N m x ≐ jetZero q F N := by
  apply sequence_congr_bounded (jetSumBody f) (var 1)
  ipra_enter [hi] with [h] using [subst_jetVanish,subst_jetSum,subst_jetSumData,subst_coeffZero]
  exact (sequence_decode _ hi).eqSymm.eqTrans (jet_vanish_at _ _ _ _ _ _ h hi hi)

theorem gap_term_vanish (p F R S N A e j C a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) :
    Γ ⊢[PRAAx] jetVanish p F N (gapTerm p F R S N A e j C) (a*pw p j) := by
  refine jet_vanish_act _ _ _ _ _ _ _ _ ?_
  refine jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA) ?_
  exact mul_le_mul_left a (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right _ (le_add_left _ _)))

theorem gap_row_out (p F R S N A E Λ r j a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) (endAt : Γ ⊢[PRAAx] le N (a*pw p j)) :
    Γ ⊢[PRAAx] gapSeriesRow p F R S N A E Λ r j ≐ jetZero p F N := by
  refine jet_sum_vanish_zero _ _ _ _ _ _ ?_
  refine jet_vanish_weaken _ _ _ _ _ _ ?_ endAt
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hA] using [subst_gapData,subst_jetVanish]
  ipra_rw [gap_edge_at] using [subst_jetVanish]
  exact gap_term_vanish _ _ _ _ _ _ _ _ _ _ hA

theorem gap_series_cut (p F R S N A E Λ r d T a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish p F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) (hT : Γ ⊢[PRAAx] le T d) :
    Γ ⊢[PRAAx] gapSeries p F R S N A E Λ r d ≐ gapSeries p F R S N A E Λ r T := by
  refine jet_sum_extend _ _ _ _ _ _ _ hp hT ?_
  ipra_enter [_hd,hj] with [hp,hA,endAt] using [subst_gapData,subst_jetVanish]
  exact (gap_index_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (gap_row_out _ _ _ _ _ _ _ _ _ _ _ hA
      (le_trans endAt (mul_le_mul_left _ (pw_le_pw_exp hp hj))))

#print axioms word_cut_at
#print axioms jet_sum_vanish_zero
#print axioms gap_term_vanish
#print axioms gap_row_out
#print axioms gap_series_cut

end LeanProofs.IPRA.Algebra.FiniteSeries
