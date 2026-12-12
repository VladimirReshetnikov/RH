import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowRemainderDistance
import IPRADerivations.Foundations.DyadicGain

/-! Pay integer rounding on the selected physical window with an
explicit polynomial mesh and the row's exponential integer cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderWindowRowCutoff (rowCutoff rowExponent row_cutoff_dyadic_lower row_cutoff_power_budget)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ordinary harmonic mesh need only pay this polynomial error
budget after choosing the original fine geometric grid. -/
def meshBudget (g : Grid) (x b : PTm n) : PTm n :=
  let a := scalarAt g.scale x
  let s := scalarAt g.denominator x
  pw a b*(num 6+two*(pw a (num 4)*s))

private theorem polynomial_paid_by_cutoff (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le (b+num 8) a) :
    Γ ⊢[PRAAx] le (pw a b*(num 8*(pw a (num 4)+two)+one)) (pw two (pw a two)) := by
  let P := pw a (num 4)
  have floor : Γ ⊢[PRAAx] le (num 16) P :=
    le_congr (pw_numeral 2 4) (.eqRefl _) (pw_le_pw (num 4) (by ipra_le! with [ha]))
  have linear : Γ ⊢[PRAAx] le (num 8*(P+two)+one) (P*P) := by
    ipra_le! with [floor, mul_le_mul_right P floor]
  have samePower : Γ ⊢[PRAAx] pw a b*(P*P) ≐ pw a (b+num 8) :=
    (congrMul (.eqRefl _) ((pw_add a (num 4) (num 4)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl a)))).eqTrans (pw_add a b (num 8)).eqSymm
  have power : Γ ⊢[PRAAx] le (pw a (b+num 8)) (pw two (pw a two)) :=
    le_trans (le_congr (.eqRefl _) (pw_pow two a (b+num 8)) (pw_le_pw (b+num 8) (amplitude_absorb a)))
      (pw_le_pw_exp (by ipra_pos) (le_congr (.eqRefl _) (Common.pw_two a).eqSymm (mul_le_mul_left a ha)))
  exact le_trans (le_congr (.eqRefl _) samePower (mul_le_mul_left (pw a b) linear)) power

/-- Any comparison with the exact floor and mesh radius can be paid at
`2/a^b` uniformly on the original selected window. -/
theorem pay_floor_distance (g : Grid) (i x b M u v : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt g.denominator x))
    (ha : Γ ⊢[PRAAx] le (b+num 8) (scalarAt g.scale x))
    (hM : Γ ⊢[PRAAx] le one M)
    (hMesh : Γ ⊢[PRAAx] le (meshBudget g x b) M)
    (hleft : Γ ⊢[PRAAx] le (scalarAt g.denominator x*pw (scalarAt g.scale x) two)
      (pw (scalarAt g.scale x) (num 3)*i))
    (hright : Γ ⊢[PRAAx] le (pw (scalarAt g.scale x) (num 3)*i)
      (pw (scalarAt g.scale x) (num 4)*scalarAt g.denominator x))
    (comparison :
      let N := rowCutoff g i x
      let r := rowExponent g i x
      let e := pw (scalarAt g.scale x) (num 3)*i
      Γ ⊢[PRAAx] distanceBounded u v ((num 8*(r+one)+one)*M+(num 6+two*e)*N) (N*M)) :
    Γ ⊢[PRAAx] distanceBounded u v two (pw (scalarAt g.scale x) b) := by
  let a := scalarAt g.scale x
  let s := scalarAt g.denominator x
  let r := rowExponent g i x
  let e := pw a (num 3)*i
  let N := rowCutoff g i x
  let P := pw a (num 4)
  let B := pw a b
  let C := num 8*(r+one)+one
  let E := num 6+two*e
  have hN := row_cutoff_dyadic_lower g i (pw a two) x hS hleft
  have hR : Γ ⊢[PRAAx] le r (P+one) := Common.mul_cancel_le hS
    (by ipra_le! with [(row_cutoff_power_budget g i x hS).andE₂, hright])
  have capC : Γ ⊢[PRAAx] le C (num 8*(P+two)+one) := by ipra_le! with [hR] using [C]
  have capE : Γ ⊢[PRAAx] le E (num 6+two*(P*s)) := by ipra_le! with [hright] using [E, e, P, a, s]
  have floorCost : Γ ⊢[PRAAx] le (B*C) N :=
    le_trans (mul_le_mul_left B capC) (le_trans (polynomial_paid_by_cutoff a b ha) hN)
  have meshCost : Γ ⊢[PRAAx] le (B*E) M := le_trans (mul_le_mul_left B capE) hMesh
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos) hN
  have hb : Γ ⊢[PRAAx] le one B := pw_one_le (by ipra_le! with [ha] using [a]) b
  exact distance_radius_mono _ _ (C*M+E*N) (N*M) two B (by ipra_pos [hn, hM]) hb
    (by ipra_le! with [mul_le_mul_right M floorCost, mul_le_mul_right N meshCost]) comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorPayment
