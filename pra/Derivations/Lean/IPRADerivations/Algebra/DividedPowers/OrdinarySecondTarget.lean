import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.LogSecondTarget

/-! Read the signed second derivative target as a product in the ordinary jet ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem scalar_cube (p : PTm n) :
    scalar c (pw p (succ two)) = (scalar c p)^3 := by
  unfold scalar
  rw [← constant_congr c (coeff_power_scaled_unit _ _ _ _ _ _ c.hq c.hF c.hR),
    constant_power_succ]
  change constant c (coeffPower _ _ _ _ _ (succ (succ zero))) * _ = _
  rw [constant_power_succ, constant_power_succ,
    constant_congr c (coeff_power_zero _ _ _ _ _),
    show constant c (coeffUnit c.q c.F c.R c.S) = 1 from rfl]
  ring

theorem of_jet_second_target (p X G : PTm n) :
    let Z := indeterminateJet c.q c.F c.R c.S c.N
    ofJet c (logSecondTarget c.q c.F c.R c.S c.N p X G) =
      -((scalar c p)^3 * (constant c X)^2 * (ofJet c Z)^2 * ofJet c G) := by
  unfold logSecondTarget
  dsimp only
  rw [of_jet_neg, of_jet_scale, scalar_cube, of_jet_act, of_jet_act, of_jet_mul, of_jet_mul]
  ring

#print axioms scalar_cube
#print axioms of_jet_second_target

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
