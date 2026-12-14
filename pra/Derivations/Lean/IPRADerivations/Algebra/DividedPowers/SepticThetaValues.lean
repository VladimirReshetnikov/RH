import IPRADerivations.Algebra.DividedPowers.SepticMap
import IPRADerivations.Algebra.DividedPowers.TableFinite

/-! # The theta factor of the degree-seven map and its derivatives

Four coefficient readings determine the cubic P and both of its
derivatives. The formal derivative program is applied twice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

def septicRowP {R : Type*} [CommRing R] (k : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * k
  | 2 => 7
  | 3 => k
  | _ => 0

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_finite_second_derivative_of_rows (x A : PTm n) (d : ℕ) (r : ℕ → Carrier c)
    (h : ∀ j, j ≤ d + 2 → rowValue c A j = r j) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x
      (polyDerivative c.q c.F (succ (num d)) (polyDerivative c.q c.F (succ (num (d + 1))) A))) =
    finiteValue (fun j => ((j : Carrier c) + 1) * ((j : Carrier c) + 2) * r (j + 2)) (ofTable c x) d := by
  rw [of_table_finite_derivative]
  refine finiteValue_congr _ _ fun j hj => ?_
  rw [rowValue_derivative c A (Nat.succ_le_succ hj), h _ (Nat.succ_le_succ (Nat.succ_le_succ hj)),
    Nat.cast_succ]
  ring

theorem of_table_septicP (x P : PTm n) (k : Carrier c)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = septicRowP k j) :
    let Px := polyDerivative c.q c.F (succ (num 2)) P
    let Pxx := polyDerivative c.q c.F (succ (num 1)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 3) (succ c.N) x P) = septicP k (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x Px) = septicPx k (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 1) (succ c.N) x Pxx) = septicPxx k (ofTable c x) := by
  refine ⟨(of_table_finite_of_rows c x P 3 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 2 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 1 _ hP).trans ?_⟩
  all_goals norm_num [finiteValue, septicRowP, septicP, septicPx, septicPxx]

#print axioms of_table_finite_second_derivative_of_rows
#print axioms of_table_septicP

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
