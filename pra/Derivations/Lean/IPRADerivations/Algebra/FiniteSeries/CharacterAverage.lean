import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.CharacterPartners
import IPRADerivations.Algebra.FiniteSeries.ShiftedCharacter
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # Character averaging for univariate jets

Weight the rescaling by Z^i with V^i, where V is inverse to Z^a.
The sum selects degrees congruent to a modulo m, retaining the
factor m even when division by m is unavailable. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_one select_zero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def characterAverageBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  let powers := coeffPower (fstT a) (sndT a) (fstT b) (sndT b)
  jetAct (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (powers (fstT u) (var 0))
    (jetRescale (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (powers (sndT c) (var 0)) (sndT u))

theorem character_average_body_at (q F R S N Z V A i : PTm n) :
    Γ ⊢[PRAAx] inst2 characterAverageBody i (tripleData q F R S N Z V A) ≐
      jetAct q F R S N (coeffPower q F R S V i) (jetRescale q F R S N (coeffPower q F R S Z i) A) := by
  ipra_eval [characterAverageBody,tripleData,subst_jetAct,subst_jetRescale,subst_coeffPower]

def characterAverage (q F R S N Z V A m : PTm n) :=
  jetSum characterAverageBody q F N m (tripleData q F R S N Z V A)
omit [Coefficients] in
ipra_subst characterAverage [subst_jetSum,subst_tripleData]

private theorem weighted_rescale_at (q F R S N Z V A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (jetAct q F R S N (coeffPower q F R S V i)
      (jetRescale q F R S N (coeffPower q F R S Z i) A)) j ≐
      coeffMul q F R S (coeffPower q F R S (coeffMul q F R S (coeffPower q F R S Z j) V) i)
        (entry A j) := by
  refine (jet_act_at _ _ _ _ _ _ _ _ hj).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hj)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
  refine (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_power_swap _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm

theorem character_average_at (q F R S N Z V A m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (characterAverage q F R S N Z V A m) i ≐
      coeffMul q F R S (coeffSum geomBody q F m
        (geomArgs q F R S (coeffMul q F R S (coeffPower q F R S Z i) V))) (entry A i) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans (Prf.eqSymm ?_)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (fold_product _ _ _ _ _ _ _ _ _ _ pos ?_)
  ipra_enter [_hj] with [hq,hF,hR,hi,pos] using [subst_coeffMul,subst_entry,subst_inst2,
    subst_geomArgs,subst_coeffPower,subst_tripleData,pw]
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (geom_at _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqSymm ?_)
  refine (jet_slice_at _ _ _ _).eqTrans ?_
  exact (entry_congr (character_average_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (weighted_rescale_at _ _ _ _ _ _ _ _ _ _ hq hF hR hi)

variable [ModularCoefficients]

theorem congruence_part_scaled (q F N m a A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetScale q F N m (congruencePart q F N m a A)) i ≐
      coeffScale q F (select (eqb (rem i m) (rem a m)) zero m) (entry A i) := by
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  ipra_cases (eq_or_ne (rem i m) (rem a m)) as [same,diff] with [hq,hi]
  · ipra_rw [select_one _ _ _ (eqb_of_eq same)] using [subst_coeffScale]
    exact scalar_right_congr _ _ _ (congruence_part_keep _ _ _ _ _ _ _ hi same)
  · ipra_rw [select_zero _ _ _ (eqb_of_ne diff)] using [subst_coeffScale]
    exact (scalar_right_congr _ _ _ (congruence_part_drop _ _ _ _ _ _ _ hi diff)).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)).eqSymm)

theorem character_average (q F R S N Z V A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z a) V ≐ coeffUnit q F R S)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A) :
    Γ ⊢[PRAAx] characterAverage q F R S N Z V A m ≐
      jetScale q F N m (congruencePart q F N m a A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,hm,hz,pair,fixed] using [subst_characterAverage,subst_congruencePart,
    subst_jetScale,subst_jetAct,subst_coeffPower,subst_coeffMul,subst_coeffUnit,subst_separatedPowers,pw]
  have pos := le_trans Common.one_le_two hq
  refine (character_average_at _ _ _ _ _ _ _ _ _ _ hq hF hR hi).eqTrans ?_
  refine Prf.eqTrans ?_ (congruence_part_scaled _ _ _ _ _ _ _ pos hi).eqSymm
  refine (mul_pair_congr _ _ _ _ (shifted_character_sum _ _ _ _ _ _ _ _ _ hq hF hR hm hz pair)
    (.eqRefl _)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fixed (.eqRefl _))

#print axioms character_average_body_at
#print axioms subst_characterAverage
#print axioms character_average_at
#print axioms congruence_part_scaled
#print axioms character_average

end LeanProofs.IPRA.Algebra.FiniteSeries
