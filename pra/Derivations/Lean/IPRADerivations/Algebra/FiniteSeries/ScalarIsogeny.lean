import IPRADerivations.Algebra.FiniteSeries.IsogenyCongruence
import IPRADerivations.Algebra.FiniteSeries.FullKernelJet
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.ProjectDivisibleScale
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # Isogeny reduction at the scalar p

In the full-width residue algebra use P = p and K = 1. The
complementary factor and nilpotence bound are automatic. Keeping
all coordinates makes the kernel exactly the multiples of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_isogeny_reduction (p k D R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let q := pw p k
    Γ ⊢[PRAAx] isogenyReduction q p D D R S (residueRelation q p D R) s
      (coeffScalar q D R S p) (coeffUnit q D R S) k := by
  intro q
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  have div := base_divides_power p k hp hk
  have hom := PackedMonicCoefficients.full_hom q p D R S s hq hp div hD hR
  unfold isogenyReduction
  refine .andI hq (.andI hD (.andI hR (.andI div (.andI hD (.andI (le_refl _)
    (.andI (residue_relation_lt _ _ _ _ pos) (.andI hom (.andI ?_ (.andI ?_ ?_)))))))))
  · exact (project_body _ _ _).eqSymm.eqTrans (project_modulus_scale _ _ _ _ _ pos big div (le_refl _))
  · exact scalar_unit_fixed _ _ _ _ _ hq hD hR
  · exact coeff_multiple_nilpotent _ _ _ _ _ _ _ hp hk hD hR (le_refl _)

theorem scalar_isogeny_parameter (p d D R S A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] isogenyEquation q p D R S d (coeffScalar q D R S p) A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p D (succ d) E ≐
      jetMonomial p D (succ d) m (coeffUnit p D (residueRelation (pw p (d+d)) p D R) S)) :
    let q := pw p (d+d)
    let N := succ d
    let Y := dividedParameter q p D d A
    let Z := jetAdd q D N (indeterminateJet q D R S N) (jetPower q D R S N Y m)
    Γ ⊢[PRAAx] A ≐ jetDilation q D N p Y ⋏ jetVanish q D N Y one ⋏
      Y ≐ jetAdd q D N Z (jetScale q D N p (fullKernelJet q p D N Y Z)) := by
  intro q N Y Z
  have hk := le_trans hd (le_add_right d d)
  have data := scalar_isogeny_reduction p (d+d) D R S S hp.andE₁ hk hD hR
  have answer := isogeny_parameter_congruence _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd data eq hm red
  have pos := le_trans Common.one_le_two hp.andE₁
  have big := pw_one_le pos (d+d)
  have lift := full_kernel_jet q p D N Y Z big pos (base_divides_power _ _ hp.andE₁ hk) answer.andE₂
  exact .andI (isogeny_dilation_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ hp data eq)
    (.andI answer.andE₁ ((divided_parameter_normal _ _ _ _ _ big).eqSymm.eqTrans lift))

#print axioms scalar_isogeny_reduction
#print axioms scalar_isogeny_parameter

end LeanProofs.IPRA.Algebra.FiniteSeries
