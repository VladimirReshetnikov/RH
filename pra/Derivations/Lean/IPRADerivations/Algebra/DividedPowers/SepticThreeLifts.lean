import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.DividedPowers.TableHalving

/-! # A fourth root of 28 at the inert prime three

Lift s² = 7 starting at 2, so s = 2 + 3C with an explicit C.
The same iteration with input −4C gives v² = 2s, hence v⁴ = 28.
No division by three is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def septicThreeCorrection (q F R S j i : PTm n) :=
  let U := coeffUnit q F R S
  let p := coeffScale q F (num 3) U
  squareLiftCorrection q F R S p (coeffScale q F (pred q) (coeffScale q F two U)) j i
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicThreeCorrection [subst_squareLiftCorrection,subst_coeffScale,subst_coeffUnit]

def septicThreeRoot (q F R S j i : PTm n) :=
  let U := coeffUnit q F R S
  let p := coeffScale q F (num 3) U
  squareLift q F R S p (coeffScale q F (pred q) (coeffScale q F two U)) j i
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicThreeRoot [subst_squareLift,subst_coeffScale,subst_coeffUnit]

def septicThreeFourth (q F R S j i : PTm n) :=
  let p := coeffScale q F (num 3) (coeffUnit q F R S)
  let C := septicThreeCorrection q F R S j i
  squareLift q F R S p (coeffScale q F (pred q) (coeffScale q F (num 4) C)) j i
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicThreeFourth [subst_squareLift,subst_coeffScale,subst_coeffUnit,subst_septicThreeCorrection]

theorem septic_three_lifts (j i : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : let p := coeffScale c.q c.F (num 3) (coeffUnit c.q c.F c.R c.S)
      Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S p i ≐ coeffZero c.q c.F) :
    let s := constantTable c (septicThreeRoot c.q c.F c.R c.S j i)
    let v := constantTable c (septicThreeFourth c.q c.F c.R c.S j i)
    s ^ 2 = 7 ∧ v ^ 2 = 2 * s ∧ v ^ 4 = 28 := by
  intro s v
  let U := coeffUnit c.q c.F c.R c.S
  let p := coeffScale c.q c.F (num 3) U
  let C := septicThreeCorrection c.q c.F c.R c.S j i
  have hp : constantTable c p = 3 := by
    unfold p U
    rw [constant_table_scale,table_scalar_num,constant_table_one]
    norm_num
  have neg (x : PTm n) : constantTable c (coeffScale c.q c.F (pred c.q) x) = -constantTable c x :=
    of_table_const_neg c x
  have h : s ^ 2 = 7 := by
    apply table_two_cancel c odd
    refine (constant_square_lift c p (coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F two U)) _ _ inv nil).trans ?_
    unfold U
    rw [hp,neg,constant_table_two,constant_table_one]
    norm_num
  have hs : s = 2 + 3 * constantTable c C := by
    change constantTable c (coeffAdd c.q c.F (coeffScale c.q c.F two U)
      (coeffMul c.q c.F c.R c.S p C)) = _
    unfold U
    rw [constant_table_add,constant_table_two,constant_table_one,constant_table_mul,hp,_root_.mul_one]
  have g : v ^ 2 = 2 * s := by
    apply table_two_cancel c odd
    refine (constant_square_lift c p (coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F (num 4) C))
      _ _ inv nil).trans ?_
    rw [hp,neg,constant_table_scale,table_scalar_num,hs]
    norm_num
    ring
  exact ⟨h,g,by linear_combination (v ^ 2 + 2 * s) * g + 4 * h⟩

#print axioms septic_three_lifts

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
