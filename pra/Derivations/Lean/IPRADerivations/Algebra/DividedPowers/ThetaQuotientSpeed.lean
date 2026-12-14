import IPRADerivations.Algebra.DividedPowers.CurveThetaMotion
import IPRADerivations.Algebra.DividedPowers.TableInitial

/-! # Difference of the theta slopes for a map of prescribed degree

For a speed r and a constant multiplier k, the logarithmic
derivative of the quotient has negative r V(rz) − k V(z).
Work directly with this difference to avoid dividing by either
theta factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open SeriesExpr

private def quotientSpeed (r k v V : PTm n) : SeriesExpr (PTm n) :=
  .sum (prod (atom r) (atom V)) (.neg (prod (atom k) (atom v)))

variable [ModularCoefficients] (c : TableContext Γ)

def thetaQuotientSpeed (r k v V : PTm n) :=
  tableEval c.q c.F c.R c.S (succ c.N) (quotientSpeed r k v V)

omit [ModularCoefficients] in
theorem theta_quotient_initial (r k v V : PTm n)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (thetaQuotientSpeed c r k v V) zero ≐ coeffZero c.q c.F :=
  table_eval_initial _ _ _ _ _ _ (table_modulus_pos c) c.hF (Common.one_le_succ _)
    ⟨Or.inr iV, Or.inr iv⟩

theorem theta_quotient_value (r k v V : PTm n) :
    let t := ofTable c
    t (thetaQuotientSpeed c r k v V) = t r * t V - t k * t v := by
  dsimp only
  rw [thetaQuotientSpeed, of_table_eval c _ _ (le_succ_self _)]
  simp only [quotientSpeed, value, sub_eq_add_neg]

theorem theta_quotient_slope {r k v V b x X f F : PTm n}
    (hr : slope c r = 0) (hk : slope c k = 0)
    (h : thetaMotion c b x v f 1) (H : thetaMotion c b X V F (ofTable c r)) :
    let t := ofTable c
    slope c (thetaQuotientSpeed c r k v V) =
      t r ^ 2 * (t b + t X) - t k * (t b + t x) := by
  rw [thetaQuotientSpeed, slope_eval c _ _ (le_refl _)]
  simp only [quotientSpeed, tangent, value, hr, hk, h.1, H.1]
  ring

#print axioms theta_quotient_initial
#print axioms theta_quotient_value
#print axioms theta_quotient_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
