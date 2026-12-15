import IPRADerivations.Algebra.DividedPowers.SecondOrderRescale
import IPRADerivations.Algebra.DividedPowers.SignedThetaColumn
import IPRADerivations.Algebra.DividedPowers.CurveSecondOrder

/-! # A fixed integer table for a rescaled translated curve

If z⁴ clears the forcing term and z² clears the linear coefficient,
compute all theta derivatives at the new scale by the same signed
integer recurrence, independently of the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem rescale_constant (z a : PTm n) :
    rescaleHom c z (constantTable c a) = constantTable c a :=
  rescale_const c z c.N a (le_refl _)

theorem curve_integer_rescale (a z : PTm n) (b : ℕ) (C : PTm n)
    (force : constantTable c z ^ 4 * 2 = (b : Carrier c))
    (linear : constantTable c z ^ 2 * constantTable c a ^ 2 =
      constantTable c (pairImage c.q c.F c.R c.S C)) :
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let d := atLength c (succ c.N)
    rescaleHom d z (ofTable d (sequence readT (succ c.N) H)) =
      ofTable d (integerColumn b readT c.q c.F c.R c.S c.N C) := by
  have h := second_order_rescale c z (curve_second_order c a (coeffZero c.q c.F))
  dsimp only at h
  rw [map_pow,rescale_constant,linear,constant_table_zero,map_zero,show constantTable c z ^ 2 * 0 = 0 by ring,
    map_ofNat,force] at h
  exact (second_order_theta_unique c h (integer_second_order c b C)).2.2.2

#print axioms rescale_constant
#print axioms curve_integer_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
