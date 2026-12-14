import IPRADerivations.Algebra.FiniteSeries.CoefficientMap
import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.Algebra.FiniteSeries.RootSeparation

/-! # Transport separated powers through a coefficient homomorphism

Map the inverse equation itself, so the target may have
zero divisors and the homomorphism may have a kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_separator (f : PTm 2) (q F R S p J r s x A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (sep : Γ ⊢[PRAAx] separatedFromOne q F R S A) :
    Γ ⊢[PRAAx] separatedFromOne p J r s (inst2 f A x) := by
  unfold separatedFromOne at sep
  ipra_obtain inv := sep with [hom] using [subst_separatedFromOne,subst_inst2,subst_coeffHom]
  refine separated_from_inverse _ _ _ _ _ (inst2 f (var 0) (Syn.shift x)) ?_
  refine (congrInst2 f inv (.eqRefl _)).eqTrans ?_
  exact (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (sum_congr _ _ hom.andE₂.andE₁ (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom))

theorem map_separated_powers (f : PTm 2) (q F R S p J r s x Z m : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (root : Γ ⊢[PRAAx] separatedPowers q F R S Z m) :
    Γ ⊢[PRAAx] separatedPowers p J r s (inst2 f Z x) m := by
  unfold separatedPowers at *
  refine .andI ?_ ?_
  · refine (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans ?_
    exact (congrInst2 f root.andE₁ (.eqRefl _)).eqTrans hom.andE₂.andE₁
  · have powers := root.andE₂
    ipra_enter [hi,ne] with [hom] using [subst_coeffHom,subst_inst2]
    ipra_scope i sh Δ shifting [Z]
    ipra_rw [(coeff_map_power f _ _ _ _ _ _ _ _ _ Z' i hom).eqSymm] using [subst_separatedFromOne]
    exact map_separator _ _ _ _ _ _ _ _ _ _ _ hom ((powers.allOpen.wk2.impE hi).impE ne)

#print axioms map_separator
#print axioms map_separated_powers

end LeanProofs.IPRA.Algebra.FiniteSeries
