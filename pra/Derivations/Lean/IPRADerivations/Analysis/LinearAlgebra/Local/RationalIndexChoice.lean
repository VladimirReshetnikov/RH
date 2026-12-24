import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnAdjustment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.DiophantineNumberTheory.CoprimeFactorChoice

/-! # Preparing an arbitrary integral input for multiplication

Test only the proposed index. When it fails the test, use index one.
The interpolation at that index already gives the unit matrix, even for
a singular input. No conditional choice of the coordinates is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialAvoidance (clean)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialPowerSelector (selector)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor
  (choose choose_cases good_of_split subst_good)
open RationalIntegralBlocks (integerRect integerBasis integer_regular)
open RationalRegularInterpolation (reg_interpolate)
open RationalScalarInterpolation (selected_one selected_avoids)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m X r t C : PTm n}

theorem adjust_unit (C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (hit : Γ ⊢[PRAAx] t ≐ one) :
    Γ ⊢[PRAAx] goodClean E m (adjust e m X t C) t C := by
  have iy := RationalRegularInterpolation.integer (selector t C) ie ix
  have ib := integer_regular base iy
  have rel := reg_interpolate X (selector t C) alg
  have eq := (selected_one ib rel hit).eqTrans (hit.eqSymm.eqTrans (Common.mul_one_right t).eqSymm)
  have h := good_of_split (le_congr (.eqRefl one) hit.eqSymm (le_refl one)) (le_refl one)
    eq (coprime_one t)
  exact .andI h (clean h (selected_avoids (integer_regular base ix) ib rel))

theorem adjust_choice (r : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] le two C) :
    let t := choose r (norm E m X)
    let A := adjust e m X t C
    Γ ⊢[PRAAx] integerRect A m one ⋏ goodClean E m A t C := by
  intro t A
  refine .andI (RationalRegularInterpolation.integer (selector t C) ie ix) ?_
  ipra_rcases choose_cases r (norm E m X) as unit | hit with [alg,base,ie,ix,hm,hC]
  · exact adjust_unit C alg base ie ix unit
  refine (adjusted alg base ie ix hm hC (t := t) ?_).andE₂
  unfold t
  ipra_rw [hit.andE₁] using [subst_good]
  exact hit.andE₂

#print axioms adjust_unit
#print axioms adjust_choice

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
