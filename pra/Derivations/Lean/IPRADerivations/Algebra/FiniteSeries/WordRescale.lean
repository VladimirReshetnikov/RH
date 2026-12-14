import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Foundations.SequenceEntries

/-! # Rescale the variables of a packed series by a coefficient

Each monomial of total degree j receives the factor z^j. This
preserves the word mask and commutes with natural degree dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordRescaleBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  let j := quo (var 0) (wordBlock (fstT c) (sndT c))
  let P := coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT u) j
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) P (entry (sndT u) (var 0))

def wordRescale (q F R S d L z A : PTm n) :=
  sequence wordRescaleBody (wordLength d L) (tripleData q F R S d L z A)
omit [Coefficients] in
ipra_subst wordRescale [subst_sequence,subst_wordLength,subst_tripleData]

theorem word_rescale_at (q F R S d L z A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (wordRescale q F R S d L z A) i ≐
      coeffMul q F R S (coeffPower q F R S z (quo i (wordBlock d L))) (entry A i) := by
  refine (sequence_decode wordRescaleBody hi).eqTrans ?_
  ipra_eval [wordRescaleBody,tripleData,subst_coeffMul,subst_coeffPower,subst_wordBlock,quo,subst_entry]

theorem word_rescale_support (q F R S d L z A : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (wordRescale q F R S d L z A) := by
  unfold jetSupport
  ipra_enter [hi,out] with [hA] using [subst_jetSupport,subst_wordRescale,subst_wordLength,subst_inst2]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_support_at _ _ _ _ _ _ _ hA hi out)).eqTrans
    (empty_product _ _ _ _ _)

theorem word_rescale_dilation (q F R S d L z p A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordRescale q F R S d L z (wordDilation q F d L p A) ≐
      wordDilation q F d L p (wordRescale q F R S d L z A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_wordRescale,subst_wordDilation,subst_wordLength]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (word_dilation_at _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (word_dilation_at _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans
    (scalar_right_congr _ _ _ (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm)

theorem word_rescale_unit (q F R S d L z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let J := jetUnit q F R S (wordLength d L)
    Γ ⊢[PRAAx] wordRescale q F R S d L z J ≐ J := by
  intro J
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold J
  ipra_enter [hi] with [hq,hF,hR] using [subst_wordRescale,subst_jetUnit,subst_wordLength,pw]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetUnit jetConst
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm
  ipra_cases (zero_or_succ (var 0)) as [u,s] with [hq,hF,hR]
  · ipra_rw [u,constant_zero,quo_zero,coeff_power_zero] using [subst_coeffMul,subst_coeffPower,subst_inst2,quo]
    exact unit_square _ _ _ _ hq hF hR
  · ipra_rw [s,constant_succ] using [subst_coeffMul,subst_coeffPower,subst_inst2,quo]
    exact empty_product _ _ _ _ _

#print axioms word_rescale_at
#print axioms word_rescale_support
#print axioms word_rescale_dilation
#print axioms word_rescale_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
