import IPRADerivations.Analysis.Barnes.Taylor.Grids.EvenGrids.GaussianBarnesCanonicalCofinalTaylorEvenGridLimit
import IPRADerivations.Analysis.Barnes.Taylor.Grids.Cofinal.GaussianBarnesCanonicalCofinalTaylorGridReturn

/-!
# Adjacent two-sided windows of the original cofinal Barnes grid

The two windows at the translated center have the original observation
codes. At the starting center only the backward return can change the
code. Its certified row error controls the parity-weighted observation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalCofinalTaylorEvenGridWindows

open_ipra
open ComplexLogarithmRemainder (add bounded normSq)
open GaussianBarnesCanonicalCofinalTaylorEvenGridLimit (observed)
open GaussianBarnesCanonicalCofinalTaylorGridObservations (cofinalGrid deadline)
open GaussianBarnesCanonicalCofinalTaylorGridReturn (deadline_double_payment return_window_rows)
open GaussianBarnesCanonicalCofinalTaylorGridWindows (first_window next_window)
open GaussianBarnesCanonicalLogCofinal (source)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPolynomialForwardDifferenceGridEvenError (even_error_return observed_double_congr observedDouble)
open GaussianPolynomialForwardDifferenceGridIncrement (slice)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (ofGaussian positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "gneg" => ComplexLogarithmRemainder.neg

theorem shifted_equal (t z h R B e : PTm n) :
    Γ ⊢[PRAAx] observedDouble
      (slice (cofinalGrid t z h R B (succ e)) one (succ e))
      (slice (cofinalGrid t (add z h) (gneg h) R B (succ e)) zero (succ e)) e (ofGaussian h B) ≐
      observed t (add z h) h R B e :=
  observed_double_congr (next_window t z h R B e) (first_window t (add z h) (gneg h) R B e)

theorem centered_rate (p t z h R B H e : PTm n) (hz : Γ ⊢[PRAAx] source z R B)
    (hh : Γ ⊢[PRAAx] bounded h H) (hs : Γ ⊢[PRAAx] le (e*H) B) (hn : Γ ⊢[PRAAx] le one (normSq h))
    (ht : Γ ⊢[PRAAx] le (deadline p B e) t) :
    Γ ⊢[PRAAx] distanceBounded (observed t z h R B e)
      (observedDouble (slice (cofinalGrid t z h R B (succ e)) zero (succ e))
        (slice (cofinalGrid t (add z h) (gneg h) R B (succ e)) one (succ e)) e (ofGaussian h B)) one (unit p) := by
  let V := slice (cofinalGrid t z h R B (succ e)) zero (succ e)
  let W := slice (cofinalGrid t (add z h) (gneg h) R B (succ e)) one (succ e)
  let U := cofinalGrid t z (gneg h) R B e
  exact distance_symmetric _ _ _ _ (unit_positive p) (deadline_double_payment ht
    (even_error_return V W U (observed t z h R B e) e (ofGaussian h B) B (unit t+unit t) (unit t*unit t)
      hz.andE₁ (GaussianNamedDifferenceQuotient.parameter_lower h B (.andI hz.andE₁ hn))
      (positive_product _ _ (unit_positive t) (unit_positive t))
      (observed_double_congr (first_window t z h R B e) (.eqRefl U))
      (return_window_rows t t z h R B H e hz hh hs)))

theorem actual_Barnes_cofinal_even_windows_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (let p := var 0
       let t := var 1
       let z := var 2
       let h := var 3
       let R := var 4
       let B := var 5
       let H := var 6
       let e := var 7
       let V := cofinalGrid t z h R B (succ e)
       let W := cofinalGrid t (add z h) (gneg h) R B (succ e)
       let q := ofGaussian h B
       (observedDouble (slice V one (succ e)) (slice W zero (succ e)) e q ≐ observed t (add z h) h R B e) ⋏
         ((source z R B ⋏ (bounded h H ⋏ (le (e*H) B ⋏ (le one (normSq h) ⋏ le (deadline p B e) t)))) ⟶
           distanceBounded (observed t z h R B e)
             (observedDouble (slice V zero (succ e)) (slice W one (succ e)) e q) one (unit p))) :=
  closeUniv 8 (.andI (shifted_equal _ _ _ _ _ _) (.impI (centered_rate _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalCofinalTaylorEvenGridWindows
