import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinFineCells
import IPRADerivations.Core.BinderTactics

/-! One root clock pays both the actual Mellin power comparison and a
fixed 1/128 norm allowance for the entire complex detector mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binary_length_correct)
open RationalArgmin (rationalLE)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootPrecision (r : PTm n) : PTm n := unit (r+num 12)
ipra_subst rootPrecision

theorem root_precision_positive (r : PTm n) : Γ ⊢[PRAAx] le one (rootPrecision r) :=
  unit_positive _

theorem root_precision_pays_grid (r : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fraction (num 32) (rootPrecision r)) (fraction one (num 128)) := by
  have late : Γ ⊢[PRAAx] le (num 12) (r+num 12) :=
    le_congr (.eqRefl _) (add_comm _ _) (le_add_right (num 12) r)
  have large : Γ ⊢[PRAAx] le (num 4096) (rootPrecision r) :=
    le_congr (pw_numeral 2 12) (.eqRefl _) (GaussianExponentialReference.unit_monotone late)
  exact fraction_order _ _ _ _ (root_precision_positive r) (by ipra_pos)
    (le_congr (by ipra_ring) (one_mul _).eqSymm large)

theorem root_precision_pays_power (T r : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le r (powerPrecision T (rootPrecision r)) := by
  let H := rootPrecision r
  let A := thetaRadius T
  let budget := two*(A*A)*(H*H)
  let p := powerPrecision T H
  have hH := root_precision_positive (Γ := Γ) r
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hT] using [A, thetaRadius]
  have hFactor : Γ ⊢[PRAAx] le one (two*(A*A)*H) := by ipra_pos with [hA, hH]
  have available : Γ ⊢[PRAAx] le H budget := le_congr (one_mul H) (by dsimp only [budget]; ipra_ring)
    (mul_le_mul_right H hFactor)
  have after : Γ ⊢[PRAAx] le (succ r) (r+num 12) := by ipra_le!
  have double : Γ ⊢[PRAAx] le (two*unit r) H :=
    le_congr ((pw_succ two r).eqTrans (mul_comm _ _)) (.eqRefl _) (GaussianExponentialReference.unit_monotone after)
  have step : Γ ⊢[PRAAx] lt (unit r) (two*unit r) :=
    le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add_left (unit r) (unit_positive r))
  have strict := lt_of_lt_of_le step (le_trans double available)
  have found : Γ ⊢[PRAAx] le budget (unit p) := (binary_length_correct budget).andE₁
  ipra_cases lt_or_le p r as [early, ready] with [strict, found]
  · have upper := le_trans found (GaussianExponentialReference.unit_monotone (le_of_lt early))
    exact le_lt_absurd _ upper strict
  · exact ready

#print axioms root_precision_pays_grid
#print axioms root_precision_pays_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPrecision
