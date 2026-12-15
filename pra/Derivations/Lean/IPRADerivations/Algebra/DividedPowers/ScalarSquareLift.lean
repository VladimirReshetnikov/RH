import IPRADerivations.Algebra.DividedPowers.ScalarQuadraticIteration
import IPRADerivations.Algebra.DividedPowers.SepticThreeCurve
import IPRADerivations.Foundations.NumeralPrimes

/-! # Scalar program for the chosen square root of seven

Compute the same branch as the lifted element in any monic packet.
The iteration runs on residues of natural numbers alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def scalarSevenRoot (q j k : PTm n) :=
  let b := j * (pred q * two)
  let U := scalarIteration q (num 3) b k
  two + num 3 * (pred q * (num 4 * U))
omit [Coefficients] [ModularCoefficients] in
ipra_subst scalarSevenRoot [subst_scalarIteration,subst_num]

theorem septic_three_scalar_root (q F R S j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] septicThreeRoot q F R S j k ≐
      coeffScale q F (scalarSevenRoot q j k) (coeffUnit q F R S) := by
  let U := coeffUnit q F R S
  let L := fun m => coeffScale q F m U
  let z := coeffScale q F (pred q) (L two)
  let b := j * (pred q * two)
  let B := coeffScale q F j z
  have pos := le_trans Common.one_le_two hq
  have eb : Γ ⊢[PRAAx] B ≐ L b :=
    (scalar_right_congr _ _ _ (scale_mul q F (pred q) two U pos)).eqTrans (scale_mul _ _ _ _ _ pos)
  have it : Γ ⊢[PRAAx] quadraticIterate q F R S (L (num 3)) B k ≐
      L (scalarIteration q (num 3) b k) := by
    ipra_rw [eb] using [subst_quadraticIterate]
    exact quadratic_iterate_scalar _ _ _ _ _ _ _ hq hF hR
  have ec := (scalar_right_congr q F (num 4) it).eqTrans (scale_mul _ _ _ _ _ pos)
  have e := (scalar_right_congr q F (pred q) ec).eqTrans (scale_mul _ _ _ _ _ pos)
  refine (sum_congr q F (.eqRefl (L two)) ?_).eqTrans (scalar_add_vec _ _ _ _ _ pos).eqSymm
  exact (mul_pair_congr q F R S (.eqRefl (L (num 3))) e).eqTrans
    (scalar_unit_product _ _ _ _ _ _ hq hF hR)

theorem septic_three_scalar_radical (j k : PTm n) :
    constantTable c (septicThreeRadical c.q c.F c.R c.S j k) =
      -tableScalar c (scalarSevenRoot c.q j k) := by
  refine (of_table_const_neg c _).trans (congrArg Neg.neg ?_)
  exact constant_table_congr c (septic_three_scalar_root _ _ _ _ _ _ c.hq c.hF c.hR)

#print axioms septic_three_scalar_root
#print axioms septic_three_scalar_radical

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
