import IPRADerivations.Algebra.FiniteSeries.CubicInitial
import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Order of the horizontal coordinate

Every term of the cubic update has at least two factors from
the input coordinates. Consequently the horizontal coordinate
in the vertical parameter vanishes through its linear row. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cubic_step_order (q F R S N a Y X k : PTm n)
    (hy : Γ ⊢[PRAAx] jetVanish q F N Y k) (hx : Γ ⊢[PRAAx] jetVanish q F N X k) :
    Γ ⊢[PRAAx] jetVanish q F N (cubicStep q F R S N a Y X) (k+k) := by
  refine jet_vanish_add _ _ _ _ _ _ (jet_vanish_add _ _ _ _ _ _
    (jet_vanish_mul _ _ _ _ _ _ _ _ _ hy hy)
    (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_mul _ _ _ _ _ _ _ _ _ hx hy))) ?_
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_weaken _ _ _ _ _ _
    (jet_vanish_mul _ _ _ _ _ _ _ _ _ (jet_vanish_mul _ _ _ _ _ _ _ _ _ hx hx) hx)
    (le_add_right _ _))

theorem cubic_iteration_order (q F R S d a i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) (cubicIteration q F R S d a i) two := by
  ipra_cases (zero_or_succ i) as [z,h] with [hq]
  · ipra_rw [z,cubic_iteration_zero] using [subst_jetVanish,subst_cubicIteration]
    exact jet_vanish_zero _ _ _ _
  ipra_rw [h,cubic_iteration_succ] using [subst_jetVanish,subst_cubicIteration]
  refine jet_vanish_weaken _ _ _ _ _ _ (cubic_step_order _ _ _ _ _ _ _ _ _
    (jet_monomial_vanish _ _ _ _ _) (jet_vanish_of_constant _ _ _ _
      (cubic_iteration_initial _ _ _ _ _ _ _ hq))) ?_
  exact le_congr (by ipra_ring : _ ⊢[PRAAx] one+one ≐ two) (.eqRefl _) (le_refl _)

#print axioms cubic_step_order
#print axioms cubic_iteration_order

end LeanProofs.IPRA.Algebra.FiniteSeries
