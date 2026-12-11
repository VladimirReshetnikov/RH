import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPrefixMargin
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! Transfer the literal stored residual to a completed product with the
finite Dirichlet prefix, keeping the alternative where the prefix is large. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPrefixProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaOrdinaryPrefixMargin (bounded_or_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A small prefix pays the two Gamma replacements at unit norm. A
large prefix already gives the primitive floor. -/
theorem product_or_large_prefix
    (F p m G c g C G₀ G₁ S A₀ D₀ A₁ D₁ A₂ D₂ A₃ D₃ : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hD₀ : Γ ⊢[PRAAx] le one D₀) (hD₁ : Γ ⊢[PRAAx] le one D₁)
    (hD₂ : Γ ⊢[PRAAx] le one D₂) (hD₃ : Γ ⊢[PRAAx] le one D₃)
    (mollifier : Γ ⊢[PRAAx] bounded m C one)
    (capG : Γ ⊢[PRAAx] bounded G G₀ one) (capg : Γ ⊢[PRAAx] bounded g G₁ one)
    (full : Γ ⊢[PRAAx] distanceBounded F (qmul c p) A₀ D₀)
    (compact : Γ ⊢[PRAAx] distanceBounded c g A₁ D₁)
    (gamma : Γ ⊢[PRAAx] distanceBounded G g A₂ D₂)
    (residual : Γ ⊢[PRAAx] distanceBounded (qmul F m) (qmul G G) A₃ D₃)
    (pay₀ : Γ ⊢[PRAAx] le (C*A₀*S) D₀) (pay₁ : Γ ⊢[PRAAx] le (C*A₁*S) D₁)
    (pay₂ : Γ ⊢[PRAAx] le ((A₂*G₀+G₁*A₂)*S) D₂) (pay₃ : Γ ⊢[PRAAx] le (A₃*S) D₃) :
    Γ ⊢[PRAAx] lower p one one ⋎
      distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) S := by
  ipra_rcases (bounded_or_lower p one one (le_refl one)) as small | large
    with [hS,hD₀,hD₁,hD₂,hD₃,mollifier,capG,capg,full,compact,gamma,residual,pay₀,pay₁,pay₂,pay₃]
  · have first := distance_mul_left_one hD₀ mollifier (distance_symmetric _ _ _ _ hD₀ full)
    have cpoint := multiply_distance_bound p g c A₁ D₁ hD₁ small
      (distance_symmetric _ _ _ _ hD₁ compact)
    have second := distance_mul_left_one hD₁ mollifier cpoint
    have third := product_distance G g G g A₂ A₂ D₂ G₀ G₁ hD₂ gamma gamma capG capg
    have near₀ := distance_radius_mono _ _ _ _ one S hD₀ hS
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay₀)
      (distance_congr (qmul_congr (.eqRefl _) (qmul_commutative c p)) (qmul_commutative m F)
        (.eqRefl _) (.eqRefl _) first)
    have near₁ := distance_radius_mono _ _ _ _ one S hD₁ hS
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay₁) second
    have near₂ := distance_radius_mono _ _ _ _ one S hD₂ hS
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay₂) third
    have near₃ := distance_radius_mono _ _ _ _ one S hD₃ hS
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay₃) residual
    have join := distance_triangle_same _ _ _ _ _ _ hS
      (distance_triangle_same _ _ _ _ _ _ hS near₁ near₀)
      (distance_triangle_same _ _ _ _ _ _ hS near₃ near₂)
    have order := (qmul_commutative (Γ := bounded p one one :: Γ) m (qmul p g)).eqTrans
      ((qmul_congr (qmul_commutative p g) (.eqRefl _)).eqTrans (qmul_associative g p m))
    exact .orI₂ (distance_radius_mono_same hS (by ipra_le!)
      (distance_congr order (.eqRefl _) (.eqRefl _) (.eqRefl _) join))
  · exact .orI₁ large

#print axioms product_or_large_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPrefixProduct
