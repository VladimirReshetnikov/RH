import IPRADerivations.Algebra.DividedPowers.DescendedSepticMap
import IPRADerivations.Algebra.DividedPowers.SepticThetaValues

/-! # The descended theta factor and its derivatives

Four coefficient readings determine the cubic P and both of its
derivatives. The formal derivative program is applied twice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

def descendedRowP {R : Type*} [CommRing R] (w : R) : ℕ → R
  | 0 => 1
  | 1 => w + 3
  | 2 | 3 => 2 * w - 1
  | _ => 0

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_descendedP (x P : PTm n) (w : Carrier c)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = descendedRowP w j) :
    let Px := polyDerivative c.q c.F (succ (num 2)) P
    let Pxx := polyDerivative c.q c.F (succ (num 1)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 3) (succ c.N) x P) = descendedP w (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x Px) = descendedPx w (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 1) (succ c.N) x Pxx) = descendedPxx w (ofTable c x) := by
  refine ⟨(of_table_finite_of_rows c x P 3 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 2 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 1 _ hP).trans ?_⟩
  all_goals norm_num [finiteValue, descendedRowP, descendedP, descendedPx, descendedPxx]

#print axioms of_table_descendedP

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
