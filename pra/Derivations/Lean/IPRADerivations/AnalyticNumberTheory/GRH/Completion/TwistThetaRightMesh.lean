import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerInputProperness
import IPRADerivations.Core.Division

/-! Compare fine and coarse right endpoints using their literal indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEulerPowerInputProperness (original_power_proper)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def overshoot (i R : PTm n) : PTm n := monus R (succ (rem i R))

ipra_subst overshoot

/-- The coarse right endpoint has an explicit nonnegative difference
from the fine right endpoint of the same block. -/
theorem right_endpoint_gap (i R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] (succ i+overshoot i R ≐ R*succ (quo i R)) ⋏ le (overshoot i R) R := by
  let W := overshoot i R
  let q := quo i R
  let r := rem i R
  have div := LeanProofs.IPRA.div_mod_at (x := i) (Common.pos_of_one_le hR)
  have gap : Γ ⊢[PRAAx] R ≐ succ r+W := eq_add_of_le div.andE₂
  have read := congrAdd (congrSucc div.andE₁) (.eqRefl W)
  refine .andI (read.eqTrans ?_) (le_congr (.eqRefl _) gap.eqSymm (le_add_left W (succ r)))
  have rearrange : Γ ⊢[PRAAx] succ (R*q+r)+W ≐ R*q+(succ r+W) := by ipra_ring
  exact rearrange.eqTrans ((congrAdd (.eqRefl _) gap.eqSymm).eqTrans (by ipra_ring))

/-- A coarse endpoint read for a fine in-range index stays in the
same compact interval, including at the last fine endpoint. -/
theorem coarse_right_endpoint_le (i N R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt i (R*N)) :
    Γ ⊢[PRAAx] le (R*succ (quo i R)) (R*N) :=
  mul_le_mul_left R (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hR) hi)

/-- Reading the coarse right endpoint over the fine denominator keeps
the original power name at the same rational time. -/
theorem coarse_power_on_fine_mesh (s B i R V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hR : Γ ⊢[PRAAx] le one R)
    (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] crossEquivalent powerF powerF
      (powerData s B (R*succ (quo i R)) (R*V)) (powerData s B (succ (quo i R)) V) := by
  have hs : Γ ⊢[PRAAx] le one (succ (quo i R)) := Common.one_le_succ _
  exact original_power_proper _ _ _ _ _ _ hB
    (.andI (positive_product _ _ hR hs) (positive_product _ _ hR hV))
    (.andI hs hV) (by ipra_ring)

#print axioms right_endpoint_gap
#print axioms coarse_right_endpoint_le
#print axioms coarse_power_on_fine_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMesh
