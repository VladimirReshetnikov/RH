import IPRADerivations.Algebra.FiniteSeries.TwistSum
import IPRADerivations.Algebra.FiniteSeries.ShiftedCharacter
import IPRADerivations.Algebra.FiniteSeries.DegreeClass

/-! # Linear character averaging selects one total-degree class

The factor m is retained. The input needs only the unit action,
with no condition on its constant term or its monomial support. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_fixed_entry (q F R S N A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry A i) ≐ entry A i := by
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr ?_ (.eqRefl _))
  exact (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans fixed)

variable [ModularCoefficients]

theorem twist_projection (q F R S d L Z s A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z a)
      (coeffScalar q F R S s) ≐ coeffUnit q F R S)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A) :
    Γ ⊢[PRAAx] twistSum q F R S d L Z s A m ≐
      jetScale q F (wordLength d L) m (degreeClass q F d L m a A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,hm,hz,pair,fixed] using [subst_twistSum,subst_degreeClass,
    subst_jetScale,subst_jetMul,subst_jetUnit,subst_coeffPower,subst_coeffMul,subst_coeffScalar,
    subst_coeffUnit,subst_separatedPowers,subst_wordLength,pw]
  have pos := le_trans Common.one_le_two hq
  refine (twist_sum_at _ _ _ _ _ _ _ _ _ _ _ hq hF hR hi).eqTrans ?_
  refine Prf.eqTrans ?_ (degree_class_scaled _ _ _ _ _ _ _ _ pos hi).eqSymm
  refine (mul_pair_congr _ _ _ _ (shifted_character_sum _ _ _ _ _ _ _ _ _ hq hF hR hm hz pair)
    (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (jet_fixed_entry _ _ _ _ _ _ _ pos hF fixed hi))

#print axioms jet_fixed_entry
#print axioms twist_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
