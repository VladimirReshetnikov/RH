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
open GaussianRationalHorner (positive_product)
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
  have twoEight : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
  have aTwo := le_trans (le_trans twoEight (le_add_left (num 8) b)) ha
  have floor : Γ ⊢[PRAAx] le (num 16) P :=
    le_congr (pw_numeral 2 4) (.eqRefl _) (pw_le_pw (num 4) aTwo)
  have seventeen : Γ ⊢[PRAAx] le (num 17) (num 8*num 16) :=
    le_of_eq_add (d := num 111) (by ipra_ring)
  have small : Γ ⊢[PRAAx] le (num 17) (num 8*P) :=
    le_trans seventeen (mul_le_mul_left (num 8) floor)
  have linear : Γ ⊢[PRAAx] le (num 8*(P+two)+one) (P*P) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 8*P) small))
      (mul_le_mul_right P floor)
  have samePower : Γ ⊢[PRAAx] pw a b*(P*P) ≐ pw a (b+num 8) := by
    have eighth : Γ ⊢[PRAAx] P*P ≐ pw a (num 8) :=
      (pw_add a (num 4) (num 4)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
    exact (congrMul (.eqRefl _) eighth).eqTrans (pw_add a b (num 8)).eqSymm
  have power : Γ ⊢[PRAAx] le (pw a (b+num 8)) (pw two (pw a two)) :=
    le_trans (le_congr (.eqRefl _) (pw_pow two a (b+num 8))
      (pw_le_pw (b+num 8) (amplitude_absorb a)))
      (pw_le_pw_exp (Common.one_le_succ one)
        (le_congr (.eqRefl _) (Common.pw_two a).eqSymm (mul_le_mul_left a ha)))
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
  have hR : Γ ⊢[PRAAx] le r (P+one) :=
    Common.mul_cancel_le hS (le_congr (.eqRefl _) (by ipra_ring)
      (le_trans (row_cutoff_power_budget g i x hS).andE₂ (add_le_add_left s hright)))
  have capC : Γ ⊢[PRAAx] le C (num 8*(P+two)+one) :=
    add_le_add_right one (mul_le_mul_left (num 8)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right one hR)))
  have capE : Γ ⊢[PRAAx] le E (num 6+two*(P*s)) :=
    add_le_add_left (num 6) (mul_le_mul_left two hright)
  have floorCost : Γ ⊢[PRAAx] le (B*C) N :=
    le_trans (mul_le_mul_left B capC) (le_trans (polynomial_paid_by_cutoff a b ha) hN)
  have meshCost : Γ ⊢[PRAAx] le (B*E) M := le_trans (mul_le_mul_left B capE) hMesh
  have hn : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le (Common.one_le_succ one) _) hN
  have hb : Γ ⊢[PRAAx] le one B :=
    pw_one_le (le_trans (Common.one_le_succ (num 7)) (le_trans (le_add_left (num 8) b) ha)) b
  have pay : Γ ⊢[PRAAx] le ((C*M+E*N)*B) (two*(N*M)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right M floorCost) (mul_le_mul_right N meshCost))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hn hM) hb pay comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorPayment
