import IPRADerivations.Algebra.FiniteSeries.WordLow
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! Recover a residual on the original word indices. Only the two
sides of the comparison need to be supported on valid words.
The residual itself may have arbitrary coefficients in the gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_projection_low (d U q F E a : PTm n)
    (he : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) E (wordBlock d U * a)) :
    Γ ⊢[PRAAx] wordLow d U q F (wordProjection d U E) a := by
  unfold wordLow
  ipra_enter [hi,w,hk,ha] with [he] using [subst_jetVanish,subst_wordBlock,subst_wordLength,
    subst_wordProjection]
  refine (word_projection_at _ _ _ _ hi).eqTrans ?_
  refine jet_vanish_at _ _ _ _ _ _ he (word_index_lt _ _ _ _ w hk) ?_
  exact Division.lt_mul_of_quo_lt (word_block_pos _ _)
    (lt_congr (word_index_read _ _ _ _ w hk).andE₁.eqSymm (.eqRefl _) ha)

private theorem word_residual_at (d U q F R S B X E i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero) :
    let N := wordLength d U
    let add := jetAdd q F N B
    let act := jetAct q F R S N X
    Γ ⊢[PRAAx] entry (add (act E)) i ≐
      entry (add (act (wordTable d U q F (wordProjection d U E)))) i := by
  intro N add act
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine sum_congr _ _ (.eqRefl _) ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    ((word_table_hit _ _ _ _ _ _ hi w).eqTrans (word_projection_hit _ _ _ _ hi w)).eqSymm

theorem word_residual_equation (d U q F R S A B X E : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) B)
    (h : Γ ⊢[PRAAx] A ≐ jetAdd q F (wordLength d U) B (jetAct q F R S (wordLength d U) X E)) :
    Γ ⊢[PRAAx] A ≐ jetAdd q F (wordLength d U) B (jetAct q F R S (wordLength d U) X
      (wordTable d U q F (wordProjection d U E))) := by
  ipra_rw [h] at hA using [subst_jetSupport]
  have right := jet_support_add _ _ _ _ _ _ _ hB (jet_support_act _ _ _ _ R S _ X _
    (word_table_support d U q F (wordProjection d U E)))
  refine h.eqTrans (sequence_congr_bounded jetAddBody jetAddBody _ _ _ ?_)
  ipra_enter [hi] with [hA,right] using [subst_jetSupport,subst_wordLength,
    subst_jetAddData,subst_jetAdd,subst_jetAct,subst_wordTable,subst_wordProjection]
  ipra_scope i sh Δ shifting [d,U]
  refine (sequence_decode jetAddBody hi).eqSymm.eqTrans (Prf.eqTrans ?_ (sequence_decode jetAddBody hi))
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d' U')) zero) as [w,miss] with [hi,hA,right]
  · exact word_residual_at _ _ _ _ _ _ _ _ _ _ hi w
  · exact (jet_support_at _ _ _ _ _ _ _ hA hi miss).eqTrans
      (jet_support_at _ _ _ _ _ _ _ right hi miss).eqSymm

#print axioms word_projection_low
#print axioms word_residual_equation

end LeanProofs.IPRA.Algebra.FiniteSeries
