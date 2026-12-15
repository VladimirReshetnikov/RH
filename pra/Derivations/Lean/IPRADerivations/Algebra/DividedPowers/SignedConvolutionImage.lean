import IPRADerivations.Algebra.DividedPowers.SignedConvolution
import IPRADerivations.Algebra.DividedPowers.TableProduct

/-! # Reduction commutes with the entire signed binomial convolution

Only rows through the target degree have to agree. The truncation
length of each stored input can be larger. -/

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

variable [Coefficients] [ModularCoefficients]

def pairMatches (f : PTm 2) (q F R S A X m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    pairImage (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (inst2 f (var 0) (Syn.shift A)) ≐ entry (Syn.shift X) (var 0))
omit [Coefficients] [ModularCoefficients] in
ipra_subst pairMatches [subst_pairImage,subst_inst2,subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [ModularCoefficients] in
theorem pair_matches_at {f : PTm 2} {q F R S A X m i : PTm n}
    (rows : Γ ⊢[PRAAx] pairMatches f q F R S A X m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] pairImage q F R S (inst2 f i A) ≐ entry X i := by
  ipra_elim rows at i with [hi] using [pairMatches,subst_pairImage,subst_inst2,subst_entry]

theorem pair_convolution_image (f g : PTm 2) (q F R S A B X Y m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hx : Γ ⊢[PRAAx] pairMatches f q F R S A X m)
    (hy : Γ ⊢[PRAAx] pairMatches g q F R S B Y m) :
    Γ ⊢[PRAAx] pairImage q F R S (pairConvolution f g A B m) ≐
      binomialConvolution jetEntry jetEntry q F R S X Y m := by
  unfold pairConvolution binomialConvolution
  ipra_induct_upto (succ m) using [subst_pairImage,subst_pairPartial,subst_coeffSum,subst_crossData]
  · ipra_rw [pair_partial_zero,coeff_sum_zero] using [subst_pairImage]
    exact pair_image_zero _ _ _ _ (le_trans Common.one_le_two hq)
  · ipra_step [ih,hi] with [hq,hF,hR,hx,hy] using [subst_pairImage,subst_pairPartial,
      subst_coeffSum,subst_crossData,subst_pairMatches,pw]
    ipra_scope i sh Δ shifting [m]
    ipra_rw [pair_partial_succ,coeff_sum_succ] using [subst_pairImage]
    refine (pair_image_plus _ _ _ _ _ _ hq hF hR).eqTrans (sum_congr _ _ ih ?_)
    refine (pair_image_scale _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine .eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm
    refine scalar_right_congr _ _ _ ((pair_image_times _ _ _ _ _ _ hq hF hR).eqTrans ?_)
    exact mul_pair_congr _ _ _ _
      ((pair_matches_at hx (Common.le_of_lt_succ hi)).eqTrans (jet_entry _ _).eqSymm)
      ((pair_matches_at hy (Common.monus_le_self m' i)).eqTrans (jet_entry _ _).eqSymm)

#print axioms pair_matches_at
#print axioms pair_convolution_image

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
