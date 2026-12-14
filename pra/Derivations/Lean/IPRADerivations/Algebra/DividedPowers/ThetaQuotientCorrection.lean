import IPRADerivations.Algebra.DividedPowers.ThetaQuotientSpeed
import IPRADerivations.Algebra.DividedPowers.ThetaPairProducts

/-! # A correction factor for a theta quotient

Multiplying G by Z subtracts W from its logarithmic derivative.
The corresponding difference for the denominator is rV − kv − W.
Its cleared derivative equation determines F = GZD through the
extra row of the derivative tables, without dividing by any factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open SeriesExpr (atom)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem theta_quotient_corrected (r k v V W F G Z D dD : PTm n)
    (iD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (iF : Γ ⊢[PRAAx] entry F zero ≐ coeffUnit c.q c.F c.R c.S)
    (iG : Γ ⊢[PRAAx] entry G zero ≐ coeffUnit c.q c.F c.R c.S)
    (iZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S)
    (idD : Γ ⊢[PRAAx] entry dD zero ≐ coeffZero c.q c.F)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (iW : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F)
    (sD : slope c D = ofTable c dD)
    (sF : slope c F = -(ofTable c r * ofTable c V) * ofTable c F)
    (sG : slope c G = -(ofTable c k * ofTable c v) * ofTable c G)
    (sZ : slope c Z = -(ofTable c W) * ofTable c Z)
    (hlog : ofTable c D * slope c dD - (ofTable c dD) ^ 2 =
      -(ofTable c D) ^ 2 * (slope c (thetaQuotientSpeed c r k v V) - slope c W)) :
    let j := ofTable (atLength c (succ c.N))
    j F = j G * j Z * j D := by
  let e := atom (thetaQuotientSpeed c r k v V) - atom W
  let Q := tableEval c.q c.F c.R c.S (succ c.N) e
  have iQ := table_eval_initial c.q c.F c.R c.S (succ c.N) e (table_modulus_pos c) c.hF
    (Common.one_le_succ _) ⟨theta_quotient_initial c r k v V iv iV, iW⟩
  have sQ : slope c Q = slope c (thetaQuotientSpeed c r k v V) - slope c W :=
    (slope_eval c _ e (le_refl _)).trans (sub_eq_add_neg _ _).symm
  have val : ofTable c Q = ofTable c (thetaQuotientSpeed c r k v V) - ofTable c W :=
    (of_table_eval c _ e (le_succ_self _)).trans (sub_eq_add_neg _ _).symm
  refine table_log_derivative c D dD Q F (thetaPairL c G Z) _ _ _ iD idD iQ iF
    (table_mul_initial_unit c iG iZ) sD rfl sQ hlog ?_ (slope_mul_log c sG sZ)
  rw [sF, val, theta_quotient_value]
  ring

#print axioms theta_quotient_corrected

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
