import IPRADerivations.Algebra.DividedPowers.CurveRescale
import IPRADerivations.Algebra.DividedPowers.NumeralNorm
import IPRADerivations.Algebra.DividedPowers.TableActionSlope
import IPRADerivations.Algebra.DividedPowers.ThetaSecondOrder
import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial

/-! # Change of variable in the second-order theta equations

Under Z ↦ zZ the horizontal coordinate has weight two, its derivative
has weight three and the logarithmic derivative has weight one. No
cancellation of z is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ) (z : PTm n)

def weightedRescale (w : ℕ) (X : PTm n) :=
  jetAct c.q c.F c.R c.S (succ c.N) (coeffPower c.q c.F c.R c.S z (num w))
    (jetRescale c.q c.F c.R c.S (succ c.N) z X)

omit [ModularCoefficients] in
theorem weighted_rescale_zero (w : ℕ) (X : PTm n)
    (h : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (weightedRescale c z w X) zero ≐ coeffZero c.q c.F :=
  (jet_act_at _ _ _ _ _ _ _ zero (Common.one_le_succ _)).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_initial_zero _ _ _ _ _ _ _ h)).eqTrans
      (empty_product _ _ _ _ _))

theorem weighted_rescale_value (w : ℕ) (X : PTm n) :
    ofTable c (weightedRescale c z w X) =
      constantTable c z ^ w * rescaleHom c z (ofTable c X) := by
  rw [weightedRescale, of_table_act_long c _ _ _ (le_succ_self _), rescale_table_succ,
    ← constant_table_power_num c z w]
  rfl

theorem weighted_rescale_slope (w : ℕ) (X : PTm n) :
    slope c (weightedRescale c z w X) =
      constantTable c z ^ w * (constantTable c z * rescaleHom c z (slope c X)) := by
  rw [weightedRescale, slope_act c _ _ _ (le_refl _), slope_rescale,
    ← constant_table_power_num c z w]
  rfl

theorem second_order_rescale {A C B : Carrier c} {x u v t : PTm n}
    (s : SecondOrderTheta c C B x u v t A) :
    let r := constantTable c z
    let f := rescaleHom c z
    SecondOrderTheta c (r ^ 2 * f C) (r ^ 2 * f B)
      (weightedRescale c z 2 x) (weightedRescale c z 3 u) (weightedRescale c z 1 v)
      (jetRescale c.q c.F c.R c.S (succ c.N) z t) (r ^ 4 * f A) := by
  dsimp only
  refine ⟨weighted_rescale_zero c z _ _ s.ix, weighted_rescale_zero c z _ _ s.iu,
    weighted_rescale_zero c z _ _ s.iv, jet_rescale_initial _ _ _ _ _ _ _ c.hq c.hF c.hR s.it,
    ?_, ?_, ?_, ?_⟩
  · rw [weighted_rescale_slope, s.sx, weighted_rescale_value]
    ring
  · rw [weighted_rescale_slope, s.su, weighted_rescale_value, map_add, map_add, map_mul,
      map_ofNat, map_pow, map_mul]
    ring
  · rw [weighted_rescale_slope, s.sv, weighted_rescale_value, map_add]
    ring
  · rw [slope_rescale, s.st, weighted_rescale_value, map_mul, map_neg,
      ← rescale_table_succ c z t]
    unfold constantTable
    ring

#print axioms weighted_rescale_zero
#print axioms weighted_rescale_value
#print axioms weighted_rescale_slope
#print axioms second_order_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
