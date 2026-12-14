import IPRADerivations.Algebra.DividedPowers.ImaginaryLift

/-! # A square root after perturbing a unit square

For X nilpotent and V inverse to Y², compute H satisfying
(Y + XH)² = Y² + XA. Keeping H gives a witness to the change
of the square root even though one cannot divide by X. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def rootMultiplier (q F R S V A : PTm n) :=
  coeffScale q F (pred q) (coeffScale q F (num 8) (coeffMul q F R S V A))
omit [Coefficients] [ModularCoefficients] in
ipra_subst rootMultiplier [subst_coeffScale,subst_coeffMul]

def rootAdjustment (q F R S X Y V A j N : PTm n) :=
  let z := rootMultiplier q F R S V A
  let δ := squareLiftCorrection q F R S X z j N
  coeffScale q F (halfUnit q) (coeffMul q F R S Y δ)
omit [Coefficients] [ModularCoefficients] in
ipra_subst rootAdjustment [subst_coeffScale,subst_halfUnit,subst_coeffMul,
  subst_squareLiftCorrection,subst_rootMultiplier]

theorem constant_negative_scale (a : PTm n) :
    constantTable c (coeffScale c.q c.F (pred c.q) a) = -constantTable c a :=
  of_table_const_neg c a

theorem square_perturbation (X Y V A j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (unit : constantTable c Y ^ 2 * constantTable c V = 1) :
    let H := rootAdjustment c.q c.F c.R c.S X Y V A j N
    (constantTable c Y + constantTable c X * constantTable c H) ^ 2 =
      constantTable c Y ^ 2 + constantTable c X * constantTable c A := by
  intro H
  let z := rootMultiplier c.q c.F c.R c.S V A
  let δ := squareLiftCorrection c.q c.F c.R c.S X z j N
  let L := squareLift c.q c.F c.R c.S X z j N
  have hz : constantTable c z = -(8 * (constantTable c V * constantTable c A)) := by
    unfold z rootMultiplier
    rw [constant_negative_scale,constant_table_scale,table_scalar_num,constant_table_mul]
    norm_num
  have hL : 2 * constantTable c L ^ 2 = 8 - constantTable c X * constantTable c z :=
    constant_square_lift c X z j N inv nil
  rw [hz] at hL
  have h : 2 * (constantTable c Y + constantTable c X * constantTable c H) =
      constantTable c Y * constantTable c L := by
    have hh : 2 * constantTable c H = constantTable c Y * constantTable c δ :=
      (table_double_half c odd _).trans (constant_table_mul c Y δ)
    unfold L squareLift
    rw [constant_table_add,constant_table_two,constant_table_one,constant_table_mul]
    change _ = constantTable c Y * (2 * 1 + constantTable c X * constantTable c δ)
    linear_combination constantTable c X * hh
  apply table_two_cancel c odd
  apply table_two_cancel c odd
  apply table_two_cancel c odd
  linear_combination 2 * (2 * (constantTable c Y + constantTable c X * constantTable c H) +
    constantTable c Y * constantTable c L) * h + constantTable c Y ^ 2 * hL +
    8 * constantTable c X * constantTable c A * unit

#print axioms constant_negative_scale
#print axioms square_perturbation

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
