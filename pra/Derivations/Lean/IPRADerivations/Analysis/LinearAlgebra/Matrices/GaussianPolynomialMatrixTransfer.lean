import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianCofactorSigns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPolynomialMatrixScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianShiftedPowerColumns
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianIntegralBinomial
import IPRADerivations.Analysis.Polynomials.Products.GaussianIntegralFold

/-! # Transferring integrality from a polynomial matrix action

Absorb the signed monomial into the polynomial matrix and apply it to the
fixed integer column. The resulting coefficients are integral. Comparison
of the two shifted power columns away from zero recovers the original
matrix, even when the two degrees differ. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (integral_of_isIntCell)
open GaussianIntegerCells (integerRect)
open GaussianIntegralBinomial (monomial subst_monomial monomial_length monomial_integral monomial_value)
open GaussianIntegralProduct (scaled_integral)
open GaussianPowerColumn (powerColumn subst_powerColumn shiftedAway integerRect_of_shiftedAway)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalHorner (canonical subst_canonical qzero subst_qzero qmul subst_qmul)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminantLaplace (unitSign subst_unitSign unit_sign_integer)
open SpreadCodedMatrixAlgebra (canonicalCells matScale subst_matScale rightMap_scale_left)
open SpreadMatrixTrace (same subst_same chain flip post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y v m W k L c s b z : PTm n}

def shiftedAction (X Y v m W k c s b : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶
    same (matScale (power (var 0) (Syn.shift c))
      (rightMap (Syn.shift X) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one) (Syn.shift m) one)
      (matScale (qmul (unitSign (Syn.shift s)) (power (var 0) (Syn.shift b)))
        (rightMap (evaluatedTable (Syn.shift Y) (Syn.shift m) (Syn.shift k) (var 0))
          (Syn.shift v) (Syn.shift m) (Syn.shift k) one) (Syn.shift m) one) (Syn.shift m) one)

ipra_subst shiftedAction [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_same,
  subst_matScale,subst_power,subst_rightMap,subst_powerColumn,subst_qmul,subst_unitSign,subst_evaluatedTable]

theorem shiftedAction_at (h : Γ ⊢[PRAAx] shiftedAction X Y v m W k c s b)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    Γ ⊢[PRAAx] same (matScale (power z c) (rightMap X (powerColumn z W) m W one) m one)
      (matScale (qmul (unitSign s) (power z b))
        (rightMap (evaluatedTable Y m k z) v m k one) m one) m one := by
  ipra_elim h at z with [hc,hz] using [shiftedAction,subst_canonical,subst_qzero,subst_same,
    subst_matScale,subst_power,subst_rightMap,subst_powerColumn,subst_qmul,subst_unitSign,subst_evaluatedTable]

private theorem signed_value (s b z v : PTm n) (hY : Γ ⊢[PRAAx] integralTable Y m k L) :
    Γ ⊢[PRAAx] same (matScale (qmul (unitSign s) (power z b))
      (rightMap (evaluatedTable Y m k z) v m k one) m one)
      (rightMap (evaluatedTable (scale (scaled (monomial b b) (unitSign s)) Y m k b L) m k z)
        v m k one) m one := by
  have e := scale_value z ((scaled_length _ (unitSign s)).eqTrans (monomial_length b b)) hY
  ipra_rw [evaluation_linearity,qmul_congr (.eqRefl (unitSign s)) (monomial_value z (le_refl b))]
    at e using [subst_same,subst_matScale]
  exact flip (chain (post v one e) (rightMap_scale_left _ _ _ _ _ _))

theorem integer_transfer (hX : Γ ⊢[PRAAx] canonicalCells X m W)
    (hY : Γ ⊢[PRAAx] integralTable Y m k L) (hv : Γ ⊢[PRAAx] integerRect v k one)
    (h : Γ ⊢[PRAAx] shiftedAction X Y v m W k c s b) :
    Γ ⊢[PRAAx] integerRect X m W := by
  have hs := scale_integral_of_prefix (scaled_integral (integral_of_isIntCell (unit_sign_integer s))
    (monomial_length b b) (monomial_integral b b)) hY
  refine integerRect_of_shiftedAway (c := c) hX (coefficients_integer hs hv) ?_
  ipra_enter [hc,hz] with [h,hY,hs] using [shiftedAway,subst_shiftedAction,subst_integralTable,
    subst_canonical,subst_qzero,subst_same,subst_matScale,subst_power,subst_rightMap,subst_powerColumn,
    subst_coefficients,subst_scale,subst_scaled,subst_monomial,subst_unitSign]
  exact ipra_chain chain [shiftedAction_at h hc hz,signed_value _ _ _ _ hY,evaluate_column _ _ hs]

#print axioms subst_shiftedAction
#print axioms shiftedAction_at
#print axioms signed_value
#print axioms integer_transfer

end LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn
