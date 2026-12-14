import IPRADerivations.Algebra.FiniteSeries.WordTable
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! # Placing a finite sum in degree blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordLiftData (d U q F x : PTm n) := pairT (pairT d U) (pairT (pairT q F) x)
omit [Coefficients] in
ipra_subst wordLiftData

def wordLift (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  wordTable (fstT a) (sndT a) (fstT c) (sndT c) (inst2 g (var 0) (sndT b))

theorem word_lift_at (g : PTm 2) (d U q F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (wordLift g) i (wordLiftData d U q F x) ≐ wordTable d U q F (inst2 g i x) := by
  ipra_eval [wordLift,wordLiftData,subst_wordTable,subst_inst2]
  change Γ ⊢[PRAAx] wordTable d U q F (inst2 g i (sndT (sndT (pairT (pairT d U) (pairT (pairT q F) x))))) ≐ _
  ipra_congr (wordTable (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl d,.eqRefl U,.eqRefl q,.eqRefl F,
      congrInst2 g (.eqRefl i) (snd_pair (pairT d U) (pairT (pairT q F) x)).sndE]
    using [subst_wordTable]

theorem word_lift_support (g : PTm 2) (d U q F m x : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (jetSum (wordLift g) q F (wordLength d U) m (wordLiftData d U q F x)) := by
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_jetSupport,subst_wordLength,subst_wordLiftData,subst_inst2]
  ipra_rw [word_lift_at] using [subst_jetSupport]
  exact word_table_support _ _ _ _ _

theorem word_table_sum_at (g : PTm 2) (d U q F m x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordTable d U q F (jetSum g q F (wordBlock d U) m x)) i ≐
      entry (jetSum (wordLift g) q F (wordLength d U) m (wordLiftData d U q F x)) i := by
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [w,miss] with [hi]
  · have he : (inst2 wordMask i (pairT d U) ≐ zero) :: Γ ⊢[PRAAx] lt (rem i (wordBlock d U)) (wordBlock d U) :=
      (div_mod_at (word_block_pos d U)).andE₂
    refine (word_table_hit _ _ _ _ _ _ hi w).eqTrans ?_
    refine (jet_sum_at _ _ _ _ _ _ _ he).eqTrans (Prf.eqTrans ?_ (jet_sum_at _ _ _ _ _ _ _ hi).eqSymm)
    refine fold_congr _ _ _ _ _ _ _ ?_
    ipra_enter [_hj] with [hi,w] using [subst_wordLiftData,subst_wordBlock,subst_wordLength,subst_inst2,rem]
    refine (jet_slice_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_slice_at _ _ _ _).eqSymm)
    refine .eqSymm ((entry_congr (word_lift_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
    exact word_table_hit _ _ _ _ _ _ hi w
  · exact (jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi miss).eqTrans
      (jet_support_at _ _ _ _ _ _ _ (word_lift_support _ _ _ _ _ _ _) hi miss).eqSymm

theorem word_table_sum (g : PTm 2) (d U q F m x : PTm n) :
    Γ ⊢[PRAAx] wordTable d U q F (jetSum g q F (wordBlock d U) m x) ≐
      jetSum (wordLift g) q F (wordLength d U) m (wordLiftData d U q F x) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_wordTableData,subst_wordLength,subst_wordBlock,subst_jetSum,
    subst_jetSumData,subst_wordLiftData]
  refine (sequence_decode _ hi).eqSymm.eqTrans ?_
  exact (word_table_sum_at _ _ _ _ _ _ _ _ hi).eqTrans (sequence_decode _ hi)

#print axioms word_lift_at
#print axioms word_lift_support
#print axioms word_table_sum_at
#print axioms word_table_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
