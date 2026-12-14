import IPRADerivations.Algebra.FiniteSeries.CoefficientLift
import IPRADerivations.Algebra.FiniteSeries.RootSeparation
import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers

/-! # Lift separation from the residue algebra

An approximate inverse D of 1 − A satisfies D = (1 + pV) + AD.
The finite period of 1 + pV gives an inverse to this error factor,
so multiplying D by that inverse gives an exact witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def separationEquation (p k F R S A D V : PTm n) :=
  let q := pw p k
  D ≐ coeffAdd q F (coeffAdd q F (coeffUnit q F R S) (coeffScale q F p V)) (coeffMul q F R S A D)
omit [Coefficients] in
ipra_subst separationEquation [subst_coeffAdd,subst_coeffUnit,subst_coeffScale,subst_coeffMul,pw]

def separationError (p k F R S A : PTm n) :=
  Fm.ex (Fm.ex (separationEquation (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift k))
    (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
    (Syn.shift (Syn.shift A)) (var 1) (var 0)))
omit [Coefficients] in
ipra_subst separationError [subst_separationEquation,Syn.subst_shift,Syn.shift_subst]

variable [ModularCoefficients]

theorem separated_of_error (p k F R S A D V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : Γ ⊢[PRAAx] separationEquation p k F R S A D V) :
    Γ ⊢[PRAAx] separatedFromOne (pw p k) F R S A := by
  let q := pw p k
  let G := coeffAdd q F (coeffUnit q F R S) (coeffScale q F p V)
  let E := coeffPower q F R S G (pred (pw q k))
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have top := Common.pos_of_one_le (pw_one_le pos k)
  have inv : Γ ⊢[PRAAx] coeffMul q F R S G E ≐ coeffUnit q F R S := by
    refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
    refine (coeff_power_succ _ _ _ _ _ _).eqSymm.eqTrans ?_
    exact (coeff_power_congr _ _ _ _ (.eqRefl _) top.eqSymm).eqTrans
      (coeff_principal_period p k F R S G V hp hk hF hR (.eqRefl _))
  refine separated_from_inverse q F R S A (coeffMul q F R S D E) ?_
  unfold separationEquation at eq
  refine (mul_pair_congr _ _ _ _ eq (.eqRefl _)).eqTrans ?_
  exact (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans
    (sum_congr _ _ inv (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR))

theorem separated_of_error_witness (p k F R S A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (witness : Γ ⊢[PRAAx] separationError p k F R S A) :
    Γ ⊢[PRAAx] separatedFromOne (pw p k) F R S A := by
  unfold separationError at witness
  ipra_obtain row := witness with [hp,hk,hF,hR] using [subst_separatedFromOne,pw]
  ipra_obtain eq := row with [hp,hk,hF,hR] using [subst_separatedFromOne,pw]
  exact separated_of_error _ _ _ _ _ _ _ _ hp hk hF hR eq

theorem separated_powers_of_errors (p k F R S Z m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z m ≐ coeffUnit (pw p k) F R S)
    (errors : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ zero) ⟶
      separationError (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (coeffPower (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (Syn.shift R)
          (Syn.shift S) (Syn.shift Z) (var 0)))) :
    Γ ⊢[PRAAx] separatedPowers (pw p k) F R S Z m := by
  unfold separatedPowers
  refine .andI period ?_
  ipra_enter [hi,ne] with [hp,hk,hF,hR] using [pw]
  exact separated_of_error_witness _ _ _ _ _ _ hp hk hF hR ((errors.allOpen.wk2.impE hi).impE ne)

#print axioms subst_separationEquation
#print axioms subst_separationError
#print axioms separated_of_error
#print axioms separated_of_error_witness
#print axioms separated_powers_of_errors

end LeanProofs.IPRA.Algebra.FiniteSeries
