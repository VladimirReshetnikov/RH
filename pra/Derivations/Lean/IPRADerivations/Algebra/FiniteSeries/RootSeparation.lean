import IPRADerivations.Algebra.FiniteSeries.CharacterPoints

/-! # A constructive witness for separation in the coefficient ring -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem separated_from_inverse (p F R S A D : PTm n)
    (inv : Γ ⊢[PRAAx] D ≐ coeffAdd p F (coeffUnit p F R S) (coeffMul p F R S A D)) :
    Γ ⊢[PRAAx] separatedFromOne p F R S A := by
  unfold separatedFromOne
  refine .exI D ?_
  ipra_ind_simp [subst_coeffAdd,subst_coeffUnit,subst_coeffMul,Syn.subst_inst_shift]
  exact inv

#print axioms separated_from_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
