import IPRADerivations.Algebra.FiniteSeries.QuadraticEvaluation
import IPRADerivations.Algebra.FiniteSeries.ScaledSeeds
import IPRADerivations.Algebra.FiniteSeries.PrimitiveLift
import IPRADerivations.Algebra.FiniteFields.ScalarOrder
import IPRADerivations.Algebra.FiniteFields.Words.Separation

/-! Transport a primitive quadratic word to a coefficient algebra.
For a field word x ≠ 1, evaluate the inverse of 1 − x to separate
the corresponding coefficient from 1, with a computed error term. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {p c k F R S B : PTm n}

theorem quadratic_separation {x A : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hx : Γ ⊢[PRAAx] member p two x) (ne : Γ ⊢[PRAAx] neg (x ≐ one))
    (read : let q := pw p k
            let T := coeffScale q F (pw p (pred k))
            Γ ⊢[PRAAx] T (quadraticEval q F R S p B x) ≐ T A) :
    Γ ⊢[PRAAx] separationError p k F R S A := by
  let q := pw p k
  let t := pw p (pred k)
  let E := quadraticEval q F R S p B
  let y := separationInverse p two (rem c p) x
  have hq := le_trans (base h) (le_base_pw hk)
  have r := le_trans Common.one_le_two hq
  have split := split_precision p k hk
  have inv := separation_inverse h hx ne
  have eq := quadratic_eval_mul hq hF hR split h hb sq hx.andE₁ inv.andE₁.andE₁
  have lift := eq.eqTrans (scaled_product_congr _ _ _ _ _ _ _ r hF read (.eqRefl (coeffScale q F t (E y))))
  have unit := scalar_right_congr q F t (quadratic_eval_one (S := S) B hq hF hR (base h))
  refine separation_of_scaled _ _ _ _ _ A (E y) (base h) hk hF hR (two_digit_fixed _ _ _ _ _ r) ?_
  have sum := two_digit_sum F (coeffUnit q F R S) B one (mul p two (rem c p) x y)
    r h (le_refl _) split
  ipra_rw [← inv.andE₂] at sum using [subst_coeffScale,subst_twoDigit]
  exact sum.eqTrans (scaled_sum_congr _ _ _ _ _ r unit lift)

theorem quadratic_primitive {g : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S (quadraticEval (pw p k) F R S p B g) (pred (pw p two)) := by
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hk,hF,hR,h,hb,sq,hg] using [subst_valid,subst_generator,subst_quadraticEval,
    subst_coeffUnit,subst_coeffMul,subst_coeffScale,subst_coeffScalar,subst_separationError,subst_coeffPower,pw,rem]
  have hq := le_trans (base h) (le_base_pw hk)
  have hit := proper_power (hg.andE₂.eqTrans (FiniteFields.group_size h)) hi ne
  have eq := quadratic_eval_power (var 0) hq hF hR (split_precision _ _ hk) h hb sq hg.andE₁.andE₁
  exact quadratic_separation hk hF hR h hb sq (power_mem h hg.andE₁ _) hit eq

#print axioms quadratic_separation
#print axioms quadratic_primitive

end LeanProofs.IPRA.Algebra.FiniteSeries
