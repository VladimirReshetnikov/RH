import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.ColumnPartners

/-! # Frobenius partners for scaled character columns

If Frobenius fixes the scale and takes one evaluation point to another,
the same correspondence holds in every row of the two tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_swap (p F R S A a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffPower p F R S A a) b ≐
      coeffPower p F R S (coeffPower p F R S A b) a :=
  (coeff_power_mul _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm a b)).eqTrans
      (coeff_power_mul _ _ _ _ _ _ _ hp hF hR))

theorem character_partner (p F R S t m U X Y e u j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hu : Γ ⊢[PRAAx] lt u t) (hj : Γ ⊢[PRAAx] lt j t)
    (hU : Γ ⊢[PRAAx] coeffPower p F R S U (pw p e) ≐ U)
    (hx : Γ ⊢[PRAAx] coeffPower p F R S (entry X u) (pw p e) ≐ entry Y j) :
    Γ ⊢[PRAAx] frobeniusPartner p F R S (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) e m u j := by
  unfold frobeniusPartner
  ipra_enter [hh] with [hp,hF,hR,hu,hj,hU,hx] using [subst_characterTable,subst_coeffPower,subst_entry,pw]
  refine (coeff_power_congr _ _ _ _ (character_entry _ _ _ _ _ _ _ _ _ _ hh hu) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (character_entry _ _ _ _ _ _ _ _ _ _ hh hj).eqSymm
  refine (coeff_power_product _ _ _ _ _ _ _ hp hF hR).eqTrans (mul_pair_congr _ _ _ _ hU ?_)
  exact (coeff_power_swap _ _ _ _ _ _ _ hp hF hR).eqTrans (coeff_power_congr _ _ _ _ hx (.eqRefl _))

#print axioms coeff_power_swap
#print axioms character_partner

end LeanProofs.IPRA.Algebra.FiniteSeries
