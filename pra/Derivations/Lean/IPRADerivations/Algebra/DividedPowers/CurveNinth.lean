import IPRADerivations.Algebra.DividedPowers.CurveNinthPolynomial
import IPRADerivations.Algebra.DividedPowers.CurveEquations

/-! # Reading the ninth derivative from an encoded curve history -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

private theorem unit_value (j : ℕ) :
    constantTable c (inst2 constantBody (num j) (constantData c.q c.F (coeffUnit c.q c.F c.R c.S))) =
      if j = 0 then 1 else 0 := by
  cases j with
  | zero => exact (constant_table_congr c (constant_zero _ _ _)).trans (constant_table_one c)
  | succ j => exact (constant_table_congr c (constant_succ _ _ _ (num j))).trans (constant_table_zero c)

theorem curve_step_num (a b N H : PTm n) (j : ℕ)
    (eqs : Γ ⊢[PRAAx] curveEquations c.q c.F c.R c.S a b N H)
    (hi : Γ ⊢[PRAAx] lt (num j) N) :
    curveRowStep (constantTable c a) (readerValue c readX H) (readerValue c readY H) j := by
  have eq := curve_equations_at eqs hi
  constructor
  · refine (constant_table_congr c (readX_row eq)).trans ?_
    unfold nextX
    rw [constant_table_add,constant_table_two,constant_table_mul]
    rfl
  · refine (constant_table_congr c (readY_row eq)).trans ?_
    have minus (Y : PTm n) :
        constantTable c (coeffScale c.q c.F (pred c.q) Y) = -constantTable c Y :=
      of_table_const_neg c Y
    have triple (Y : PTm n) :
        constantTable c (coeffScale c.q c.F (succ two) Y) = 3 * constantTable c Y := by
      change constantTable c (coeffScale c.q c.F (num 3) Y) = _
      simpa using constant_table_scale_num c 3 Y
    unfold nextY
    rw [constant_table_add,constant_table_add,unit_value,triple,minus,constant_table_binomial,
      constant_table_mul,sub_eq_add_neg]
    rfl

theorem curve_ninth_rows (a b N : PTm n) (hN : Γ ⊢[PRAAx] le (num 9) N) :
    let H := curveHistory c.q c.F c.R c.S a b N
    let A := constantTable c a
    constantTable c (inst2 readX (num 9) H) = 0 ∧
      constantTable c (inst2 readY (num 9) H) = A^8 + 1944*A^4 + 48384 := by
  let H := curveHistory c.q c.F c.R c.S a b N
  have eqs := curve_history_equations (Γ := Γ) c.q c.F c.R c.S a b N
  refine curve_ninth_polynomial (constantTable c a) (readerValue c readX H) (readerValue c readY H)
    ?_ ?_ (fun j hj => curve_step_num _ _ _ _ _ _ eqs (le_trans (num_lt hj) hN))
  · exact (constant_table_congr c (readX_row eqs.andE₁)).trans (constant_table_zero c)
  · exact (constant_table_congr c (readY_row eqs.andE₁)).trans (constant_table_zero c)

theorem curve_ninth_velocity (a b N : PTm n) (hN : Γ ⊢[PRAAx] le (num 9) N) :
    let H := curveHistory c.q c.F c.R c.S a b N
    let A := constantTable c a
    2 * constantTable c (inst2 readY (num 9) H) + A * constantTable c (inst2 readX (num 9) H) =
      2*A^8 + 3888*A^4 + 96768 := by
  obtain ⟨hx,hy⟩ := curve_ninth_rows c a b N hN
  dsimp only
  rw [hx,hy]
  ring

#print axioms curve_step_num
#print axioms curve_ninth_rows
#print axioms curve_ninth_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
