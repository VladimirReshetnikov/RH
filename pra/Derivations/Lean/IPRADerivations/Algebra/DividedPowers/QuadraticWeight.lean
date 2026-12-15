import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.DividedPowers.OrdinaryQuadratic
import IPRADerivations.Algebra.DividedPowers.TableHalving
import IPRADerivations.Algebra.FiniteSeries.CoefficientHalving
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # Quadratic weights for a speed whose square is −δ

For a single coefficient β take H = −pβ/2, e = 2δβ and w = −δβ.
Then −e = 2w and pw + α²H = δH. No cancellation of p or δ is needed.
The base and extension can use different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticWeight (q F p β : PTm n) :=
  halfVector q F (coeffScale q F (pred q) (coeffScale q F p β))
omit [Coefficients] in
ipra_subst quadraticWeight [subst_halfVector,subst_coeffScale]

def quadraticShift (q F δ β : PTm n) :=
  coeffScale q F two (coeffScale q F δ β)
omit [Coefficients] in
ipra_subst quadraticShift [subst_coeffScale]

def quadraticCorrection (q F δ β : PTm n) :=
  coeffScale q F (pred q) (coeffScale q F δ β)
omit [Coefficients] in
ipra_subst quadraticCorrection [subst_coeffScale]

theorem map_quadratic_weight (f : PTm 2) (q F J x p β : PTm n)
    (scale : Γ ⊢[PRAAx] homNatScale f q F q J x) :
    Γ ⊢[PRAAx] inst2 f (quadraticWeight q F p β) x ≐
      quadraticWeight q J p (inst2 f β x) := by
  have step (a B : PTm n) := coeff_map_scale f q F q J x a a B
    (hom_nat_scale_at f q F q J x a scale)
  refine (step (halfUnit q) _).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (step (pred q) _).eqTrans (scalar_right_congr _ _ _ (step p β))

variable [ModularCoefficients] (c : TableContext Γ)

theorem quadratic_weight_double (p β : PTm n) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one) :
    2 * constantTable c (quadraticWeight c.q c.F p β) =
      -(tableScalar c p * constantTable c β) := by
  refine (table_double_half c odd _).trans ?_
  exact (of_table_const_neg c _).trans (congrArg Neg.neg (constant_table_scale c p β))

theorem quadratic_balance (p δ α β : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (fixed : FixedCoefficient c β)
    (square : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) :
    let L := coeffScale c.q c.F
    let H := quadraticWeight c.q c.F p β
    let e := quadraticShift c.q c.F δ β
    let w := quadraticCorrection c.q c.F δ β
    Γ ⊢[PRAAx] L (pred c.q) e ≐ L two w ⋏
      coeffAdd c.q c.F (L p w) (coeffMul c.q c.F c.R c.S (coeffPower c.q c.F c.R c.S α two) H) ≐
        L δ H := by
  intro L H e w
  have fw : FixedCoefficient c w := (fixed.scale δ).scale _
  have fh : FixedCoefficient c H := ((fixed.scale p).scale _).scale _
  have sq : constantTable c (coeffPower c.q c.F c.R c.S α two) = -tableScalar c δ := by
    have power : constantTable c (coeffPower c.q c.F c.R c.S α two) = constantTable c α ^ 2 :=
      of_table_const_square c α
    refine power.trans ?_
    rw [_root_.pow_two, ← constant_table_mul, constant_table_congr c square]
    exact of_table_const_neg c _
  have corr : constantTable c w = -(tableScalar c δ * constantTable c β) :=
    (of_table_const_neg c _).trans (congrArg Neg.neg (constant_table_scale c δ β))
  refine .andI ?_ ?_
  · unfold L e w quadraticShift quadraticCorrection
    have pos := table_modulus_pos c
    refine (scale_mul _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm)
    ipra_rw [mul_comm (pred c.q) two] using [subst_coeffScale]
  · have product := (FixedCoefficient.power c α two).mul H
    refine ((fw.scale p).add product).eq_of_constant (fh.scale δ) hn ?_
    rw [constant_table_add,constant_table_scale,constant_table_mul,sq,corr,constant_table_scale]
    linear_combination -tableScalar c δ * quadratic_weight_double c p β odd

#print axioms map_quadratic_weight
#print axioms quadratic_weight_double
#print axioms quadratic_balance

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
