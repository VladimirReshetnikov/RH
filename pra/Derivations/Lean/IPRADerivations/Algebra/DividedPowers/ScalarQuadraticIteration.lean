import IPRADerivations.Algebra.DividedPowers.QuadraticIteration
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # Compute the quadratic iteration on scalar inputs by modular arithmetic

The natural program reduces after every step. Its size does not
depend on the rank or multiplication table of the algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open private state_zero from IPRADerivations.Algebra.DividedPowers.QuadraticIteration

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

private def scalarStep : PTm 3 :=
  let q := fstT (var 2)
  let r := fstT (sndT (var 2))
  let b := sndT (sndT (var 2))
  rem (b + r * (var 1 * var 1)) q

def scalarIteration (q r b i : PTm n) :=
  ap2 (rec2 zero scalarStep) i (pairT q (pairT r b))
omit [Coefficients] [ModularCoefficients] in
ipra_subst scalarIteration [subst_ap2]

omit [Coefficients] [ModularCoefficients] in
theorem scalar_iteration_succ (q r b i : PTm n) :
    let u := scalarIteration q r b i
    Γ ⊢[PRAAx] scalarIteration q r b (succ i) ≐ rem (b + r * (u*u)) q := by
  refine (rec2_succ zero scalarStep i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 scalarStep i (scalarIteration q r b i) (pairT q (pairT r b)) ≐ _
  ipra_eval [scalarStep,rem]

theorem quadratic_iterate_scalar (q F R S r b i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let L := fun m => coeffScale q F m (coeffUnit q F R S)
    Γ ⊢[PRAAx] quadraticIterate q F R S (L r) (L b) i ≐ L (scalarIteration q r b i) := by
  dsimp only
  ipra_induct i using [subst_quadraticIterate,subst_coeffUnit,subst_coeffScale,subst_scalarIteration]
  · have e : Γ ⊢[PRAAx] scalarIteration q r b zero ≐ zero := by
      simpa only [scalarIteration,PTm.subst_zero] using
        rec2_zero (Γ := Γ) zero scalarStep (pairT q (pairT r b))
    ipra_rw [e] using [subst_coeffScale]
    exact (state_zero _ _ _ _ _ _).fstE.eqTrans
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ (le_trans Common.one_le_two hq) (rem_zero _)).eqSymm
  · ipra_step [ih] with [hq,hF,hR] using
      [subst_quadraticIterate,subst_coeffUnit,subst_coeffScale,subst_scalarIteration,pw]
    have pos := le_trans Common.one_le_two hq
    ipra_rw [quadratic_iterate_succ,ih,scalar_iteration_succ]
      using [subst_coeffAdd,subst_coeffMul,subst_coeffScale]
    refine (sum_congr _ _ (.eqRefl _) ?_).eqTrans
      ((scalar_add_vec _ _ _ _ _ pos).eqSymm.eqTrans (coeff_scale_rem _ _ _ _ pos))
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (scalar_unit_product _ _ _ _ _ _ hq hF hR)).eqTrans
      (scalar_unit_product _ _ _ _ _ _ hq hF hR)

#print axioms scalar_iteration_succ
#print axioms quadratic_iterate_scalar

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
