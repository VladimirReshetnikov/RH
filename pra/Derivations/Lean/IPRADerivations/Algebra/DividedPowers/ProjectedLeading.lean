import IPRADerivations.Algebra.DividedPowers.ProjectedDifferentials
import IPRADerivations.Algebra.FiniteSeries.CongruenceLeading
import IPRADerivations.Algebra.FiniteSeries.OmegaDigits

/-! # Initial and leading coefficients of the projected differentials -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem omega_digits_initial (p D I d W : PTm n)
    (hI : Γ ⊢[PRAAx] le one I) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] entry (omegaDigits p D I d W) zero ≐ entry W zero :=
  (omega_digits_at _ _ _ _ _ _ hd).eqTrans
    (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hI)))

variable [Coefficients]

theorem projected_chi_initial (q p D I R S d a E : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] entry (projectedChi q p D I R S d a E) zero ≐ coeffZero q D := by
  let X := projectedX q D R S d a E
  let W := projectedOmega q D I R S d a E
  have start := jet_vanish_of_constant q D (succ d) X (projected_x_initial _ _ _ _ _ _ _ hq he)
  have low := congruence_part_vanish q D (succ d) I (pred p) X one start
  have prod := jet_vanish_mul q D R S (succ d) _ W one zero low (jet_vanish_trivial _ _ _ _)
  exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_scale _ _ _ (pred q) _ _ prod)
    (Common.one_le_succ d) (le_congr (.eqRefl _) (add_zero one).eqSymm (le_refl one))

theorem projected_chi_leading (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (gap : Γ ⊢[PRAAx] lt (pred p) I) (live : Γ ⊢[PRAAx] lt (pred p) (succ d)) :
    Γ ⊢[PRAAx] entry (projectedChi q p D I R S d a E) (pred p) ≐
      coeffScale q D (pred q) (entry (projectedX q D R S d a E) (pred p)) := by
  refine (jet_scale_at _ _ _ _ _ _ live).eqTrans (scalar_right_congr _ _ _ ?_)
  exact congruence_part_mul_leading _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hD gap live
    (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR)
    (projected_omega_initial _ _ _ _ _ _ _ _ hq hD hR hd he)

#print axioms omega_digits_initial
#print axioms projected_chi_initial
#print axioms projected_chi_leading

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
