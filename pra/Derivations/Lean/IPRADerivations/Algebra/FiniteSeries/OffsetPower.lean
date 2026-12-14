import IPRADerivations.Algebra.FiniteSeries.OffsetProduct
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Homogeneous scaling of a power

Each factor contributes at least a units to the total degree. Terms of
the m-th power below degree a*m vanish before any scaling is applied. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_dilation_unit (q F R S d U p a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let J := jetUnit q F R S (wordLength d U)
    Γ ⊢[PRAAx] offsetDilation q F d U p a J ≐ J := by
  intro J
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold J
  ipra_enter [hi] with [hq,hF,hR] using [subst_offsetDilation,subst_jetUnit,subst_wordLength,pw]
  refine (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetUnit jetConst
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero,quo_zero,zero_monus,pw_zero] using [subst_coeffScale,subst_inst2,quo,pw]
    exact coeff_unit_one _ _ _ _ hq hF hR
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2,quo,pw]
    exact scalar_zero_vec _ _ _

theorem offset_dilation_power (q F R S d U p a A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (lowA : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) A (wordBlock d U * a)) :
    let N := wordLength d U
    Γ ⊢[PRAAx] offsetDilation q F d U p (a*m) (jetPower q F R S N A m) ≐
      jetPower q F R S N (offsetDilation q F d U p a A) m := by
  intro N
  unfold N
  ipra_induct m using [subst_offsetDilation,subst_wordLength,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_offsetDilation]
    exact offset_dilation_unit _ _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hA,lowA] using [subst_offsetDilation,subst_wordLength,
      subst_wordBlock,subst_jetSupport,subst_jetVanish,subst_jetPower]
    ipra_scope i sh Δ shifting [q,F,R,S,d,U,A]
    have low := jet_vanish_power q' F' R' S' (wordLength d' U') A' _ i lowA
    ipra_rw [mul_assoc] at low using [subst_jetVanish]
    ipra_rw [mul_succ,jet_power_succ,jet_power_succ] using [subst_offsetDilation]
    refine (offset_dilation_mul _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
      ?_ hA low lowA).eqTrans (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))
    exact jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA

#print axioms offset_dilation_unit
#print axioms offset_dilation_power

end LeanProofs.IPRA.Algebra.FiniteSeries
