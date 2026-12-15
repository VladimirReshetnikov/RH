import IPRADerivations.Algebra.FiniteSeries.WordRescale
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Scalar rescaling at multiples of a degree

If z^a = b in the coefficient algebra, rescaling any unit-fixed
packed series by z multiplies its degree-aj entries by the natural
scalar b^j. No division or invertibility is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_fixed_entry (q F R S N A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (unit : Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) A ≐ A)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let t := entry A i
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) t ≐ t := by
  have fixed := (jet_const_mul q F R S N (coeffUnit q F R S) A
    hq).eqSymm.eqTrans unit
  exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fixed (.eqRefl _))

theorem power_entry_fixed (q F R S N A r i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i N) :
    let t := entry (jetPower q F R S N A r) i
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) t ≐ t :=
  unit_fixed_entry _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR) hi

theorem rescale_unit_fixed_degree (q F R S d L z a b P e k j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (unit : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) (jetUnit q F R S (wordLength d L)) P ≐ P)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S))
    (w : Γ ⊢[PRAAx] word d L e k) (hk : Γ ⊢[PRAAx] le k d)
    (multiple : Γ ⊢[PRAAx] k ≐ a*j) :
    let i := wordIndex d L e k
    Γ ⊢[PRAAx] entry (wordRescale q F R S d L z P) i ≐ coeffScale q F (pw b j) (entry P i) := by
  intro i
  have hi := word_index_lt _ _ _ _ w hk
  have degree := (word_index_read _ _ _ _ w hk).andE₁.eqTrans multiple
  have factor := (coeff_power_congr q F R S (.eqRefl z) degree).eqTrans
    ((coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans
      ((coeff_power_congr _ _ _ _ hz (.eqRefl _)).eqTrans
        (coeff_power_scaled_unit _ _ _ _ _ _ hq hF hR)))
  refine (word_rescale_at q F R S d L z P i hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ factor (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (scalar_right_congr _ _ _ (unit_fixed_entry _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) unit hi))

theorem rescale_scalar_degree (q F R S d L z a b A r e k j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S))
    (w : Γ ⊢[PRAAx] word d L e k) (hk : Γ ⊢[PRAAx] le k d)
    (multiple : Γ ⊢[PRAAx] k ≐ a*j) :
    let P := jetPower q F R S (wordLength d L) A r
    let i := wordIndex d L e k
    Γ ⊢[PRAAx] entry (wordRescale q F R S d L z P) i ≐ coeffScale q F (pw b j) (entry P i) :=
  rescale_unit_fixed_degree _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR) hz w hk multiple

#print axioms unit_fixed_entry
#print axioms rescale_unit_fixed_degree
#print axioms power_entry_fixed
#print axioms rescale_scalar_degree

end LeanProofs.IPRA.Algebra.FiniteSeries
