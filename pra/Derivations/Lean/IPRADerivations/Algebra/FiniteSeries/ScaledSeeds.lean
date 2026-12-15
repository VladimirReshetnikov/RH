import IPRADerivations.Algebra.FiniteSeries.ResidueError
import IPRADerivations.Algebra.FiniteSeries.PowerSeparator
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds

/-! Derive the two residue witnesses for a lift from equations after
multiplying by p^(k−1). Both tests compare normalized coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_precision (p k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] pw p k ≐ pw p (pred k) * p :=
  (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans (pw_succ _ _)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]

theorem separation_of_scaled (p k F R S A D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : Γ ⊢[PRAAx] coeffScale (pw p k) F one D ≐ D)
    (sep : let q := pw p k
           let T := coeffScale q F (pw p (pred k))
           Γ ⊢[PRAAx] T D ≐ T (coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S A D))) :
    Γ ⊢[PRAAx] separationError p k F R S A := by
  let q := pw p k
  let U := coeffUnit q F R S
  let P := coeffMul q F R S A D
  let V := residueError q F p D (coeffAdd q F U P)
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have low := le_trans Common.one_le_two hp
  have norm := (scalar_sum_vec q F one U P pos).eqTrans
    (sum_congr _ _ (coeff_unit_one _ _ _ _ hq hF hR) (one_product _ _ _ _ _ _ pos))
  have row := residue_error D _ (pw_one_le low _) low (split_precision p k hk) fixed norm sep
  refine separation_error_intro p k F R S A D V ?_
  refine row.eqTrans ((add_assoc_vec _ _ _ _ _ pos).eqTrans ?_)
  exact (sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _)).eqTrans
    (add_assoc_vec _ _ _ _ _ pos).eqSymm

def inverseNormError (p k F R S Z a : PTm n) :=
  let q := pw p k
  residueError q F p (coeffMul q F R S (coeffPower q F R S Z (succ p))
    (coeffScalar q F R S a)) (coeffUnit q F R S)
omit [Coefficients] [CoordinateCoefficients] [ModularCoefficients] in
ipra_subst inverseNormError [pw,subst_residueError,subst_coeffMul,subst_coeffPower,subst_coeffScalar,subst_coeffUnit]

theorem inverse_norm_of_scaled (p k F R S Z a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : let q := pw p k
          let T := coeffScale q F (pw p (pred k))
          Γ ⊢[PRAAx] T (coeffMul q F R S (coeffPower q F R S Z (succ p)) (coeffScalar q F R S a))
            ≐ T (coeffUnit q F R S)) :
    Γ ⊢[PRAAx] inverseNormResidue p k F R S Z a (inverseNormError p k F R S Z a) := by
  have hq := le_trans hp (le_base_pw hk)
  have low := le_trans Common.one_le_two hp
  exact residue_error _ _ (pw_one_le low _) low (split_precision p k hk)
    (one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq))
    (coeff_unit_one _ _ _ _ hq hF hR) eq

#print axioms separation_of_scaled
#print axioms inverse_norm_of_scaled

end LeanProofs.IPRA.Algebra.FiniteSeries
