import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellBudget
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianEnergyOrderTest

/-! # From a linear coordinate bound to decay of the Gaussian

The shell parameter r may be any internal natural. At and above
16 B² (2N+3), failure of the box test with radius r/B at just one
observation implies the required inequality for the real time
given by one quarter of the energy. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianEnergyShell

open_ipra

open GaussianConstantName (constantF)
open GaussianNamedEnergy (scaledF scaledData inside order_of_outside)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalHorner (positive_product)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianShellBudget (rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (N B : PTm n) :=
  (two*B)*(two*B)*(two*two)*(two*N+one+two)

ipra_subst threshold

theorem four_pos : Γ ⊢[PRAAx] le (one : PTm n) (two*two) :=
  positive_product _ _ Common.one_le_two Common.one_le_two

theorem four_le (N B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (two*(two*B)) (threshold N B) := by
  have hc := positive_product (Γ := Γ) _ _ four_pos
    (le_trans (le_add_left one (two*N)) (le_add_right _ two))
  have h := Common.mul_le_mul (Common.mul_le_mul (le_refl two) hb) hc
  exact le_congr (by ipra_ring) (by unfold threshold; ipra_ring)
    (mul_le_mul_left (two*B) h)

theorem energy_budget (N B r : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le (threshold N B) r) :
    Γ ⊢[PRAAx] le ((two*B)*(two*B)*((two*two)*succ (succ (rate N r)))) (r*r) := by
  have hp := le_trans (Common.one_le_two_mul _ (Common.one_le_two_mul _ hb))
    (le_trans (four_le N B hb) hr)
  have e : Γ ⊢[PRAAx] le (succ (succ (rate N r))) ((two*N+one+two)*r) := by
    exact le_congr (by ipra_ring) (by unfold rate; ipra_ring)
      (add_le_add₂ (le_refl (rate N r)) (mul_le_mul_left two hp))
  refine le_trans ?_ (mul_le_mul_right r hr)
  exact le_congr (by ipra_ring) (by unfold threshold; ipra_ring)
    (mul_le_mul_left ((two*B)*(two*B)*(two*two)) e)

theorem time_order (f : PR 2) (t : PTm 2) (N B r m x k : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (threshold N B) r)
    (h : Γ ⊢[PRAAx] regularRows f t m x) (out : Γ ⊢[PRAAx] neg (inside f t m x k r B)) :
    Γ ⊢[PRAAx] realOrder constantF (scaledF f t)
      (naturalPoint (succ (rate N r))) (scaledData (two*two) m x) :=
  order_of_outside _ _ _ _ _ _ _ _ _ four_pos hb
    (le_trans (four_le N B hb) hr) (energy_budget N B r hb hr) h out

#print axioms four_pos
#print axioms four_le
#print axioms energy_budget
#print axioms time_order

end LeanProofs.IPRA.Analysis.GaussianEnergyShell
