import IPRADerivations.Algebra.DividedPowers.SignedHistory
import IPRADerivations.Algebra.DividedPowers.SignedConvolutionImage

/-! # Reduce each derivative column of an integer history

Every earlier row agrees with the corresponding row of the full
table. This is the prefix condition for the binomial product. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients]

def pairColumnBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  pairImage (fstT a) (sndT a) (fstT b) (sndT b)
    (inst2 f (var 0) (sndT (sndT (var 1))))

def integerColumn (b : ℕ) (f : PTm 2) (q F R S d C : PTm n) :=
  sequence (pairColumnBody f) (succ d) (productData q F R S d (integerHistory b C d))
omit [Coefficients] in
ipra_subst integerColumn [subst_sequence,subst_productData,subst_integerHistory]

theorem integer_column_at (b : ℕ) (f : PTm 2) (q F R S d C i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (integerColumn b f q F R S d C) i ≐
      pairImage q F R S (inst2 f i (integerHistory b C d)) := by
  refine (sequence_decode (pairColumnBody f) (Common.succ_le_succ hi)).eqTrans ?_
  ipra_eval [pairColumnBody,productData,subst_pairImage,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT d (integerHistory b C d))
  exact pair_image_congr _ _ _ _ (congrInst2 f (.eqRefl i) data.sndE)

theorem integer_column_matches (b : ℕ) (f : PTm 2) (q F R S d C i : PTm n)
    (hi : Γ ⊢[PRAAx] le i d)
    (rows : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
      inst2 f (var 0) (Syn.shift (integerHistory b C i)) ≐
      inst2 f (var 0) (Syn.shift (integerHistory b C d)))) :
    Γ ⊢[PRAAx] pairMatches f q F R S (integerHistory b C i) (integerColumn b f q F R S d C) i := by
  unfold pairMatches
  ipra_enter [hj] with [hi] using [subst_integerHistory,subst_integerColumn]
  refine .eqTrans ?_ (integer_column_at b _ _ _ _ _ _ _ _ (le_trans hj hi)).eqSymm
  apply pair_image_congr
  simpa only [Syn.shift,subst_integerHistory] using rows.allOpen.wk.impE hj

#print axioms integer_column_at
#print axioms integer_column_matches

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
