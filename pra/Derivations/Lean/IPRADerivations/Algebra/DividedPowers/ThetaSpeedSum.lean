import IPRADerivations.Algebra.DividedPowers.CurveThetaMotion
import IPRADerivations.Algebra.DividedPowers.TableInitial

/-! # The difference of logarithmic derivatives at four speeds

V represents the negative logarithmic derivative in the original
argument. Each term is multiplied by its own rescaling factor.
The differential system gives the slope without taking logarithms. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open SeriesExpr

private def speedSum (r s v u V W : PTm n) : SeriesExpr (PTm n) :=
  let twice := SeriesExpr.sum unit unit
  let first := prod (SeriesExpr.sum (atom r) (atom s)) (atom V)
  let second := prod (SeriesExpr.sum (atom r) (.neg (atom s))) (atom W)
  let scaled (x y : PTm n) := prod (prod twice (atom x)) (atom y)
  .sum (.sum first second) (.neg (.sum (scaled r v) (scaled s u)))

variable [ModularCoefficients] (c : TableContext Γ)

def thetaSpeedSum (r s v u V W : PTm n) :=
  tableEval c.q c.F c.R c.S (succ c.N) (speedSum r s v u V W)

omit [ModularCoefficients] in
theorem theta_speed_initial (r s v u V W : PTm n)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iu : Γ ⊢[PRAAx] entry u zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (iW : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (thetaSpeedSum c r s v u V W) zero ≐ coeffZero c.q c.F :=
  table_eval_initial _ _ _ _ _ _ (table_modulus_pos c) c.hF (Common.one_le_succ _)
    ⟨⟨Or.inr iV, Or.inr iW⟩, Or.inr iv, Or.inr iu⟩

theorem theta_speed_value (r s v u V W : PTm n) :
    let t := ofTable c
    t (thetaSpeedSum c r s v u V W) =
      (t r + t s) * t V + (t r - t s) * t W + -(2 * t r * t v + 2 * t s * t u) := by
  dsimp only
  rw [thetaSpeedSum, of_table_eval c _ _ (le_succ_self _)]
  simp only [speedSum, value, sub_eq_add_neg, one_add_one_eq_two]

theorem theta_speed_slope {r s v u V W b x z X U f g h k : PTm n}
    (hr : slope c r = 0) (hs : slope c s = 0)
    (hf : thetaMotion c b x v f (ofTable c r)) (hg : thetaMotion c b z u g (ofTable c s))
    (hh : thetaMotion c b X V h (ofTable c r + ofTable c s))
    (hk : thetaMotion c b U W k (ofTable c r - ofTable c s)) :
    let t := ofTable c
    slope c (thetaSpeedSum c r s v u V W) =
      (t r + t s) ^ 2 * (t b + t X) + (t r - t s) ^ 2 * (t b + t U) -
        2 * t r ^ 2 * (t b + t x) - 2 * t s ^ 2 * (t b + t z) := by
  rw [thetaSpeedSum, slope_eval c _ _ (le_refl _)]
  simp only [speedSum, tangent, value, hr, hs, hf.1, hg.1, hh.1, hk.1]
  ring

#print axioms theta_speed_initial
#print axioms theta_speed_value
#print axioms theta_speed_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
