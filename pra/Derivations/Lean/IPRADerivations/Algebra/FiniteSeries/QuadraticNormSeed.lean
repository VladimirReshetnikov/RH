import IPRADerivations.Algebra.FiniteSeries.QuadraticEvaluation
import IPRADerivations.Algebra.FiniteSeries.ScaledSeeds
import IPRADerivations.Algebra.FiniteSeries.MixedNorm
import IPRADerivations.Algebra.FiniteFields.QuadraticNormOrder

/-! Compute the coefficient norm and its correction from the same two
digits that specify the evaluated generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteFields.Quadratic (norm_residue)
open WordField

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p c g q t F R S B : PTm n}

theorem quadratic_eval_norm (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (split : Γ ⊢[PRAAx] q ≐ t*p)
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g) :
    let N := mixedNorm c (rem g p) (coef p g one)
    let Z := quadraticEval q F R S p B g
    Γ ⊢[PRAAx] coeffScale q F t (coeffPower q F R S Z (succ p)) ≐
      coeffScale q F t (coeffScalar q F R S N) := by
  have r := le_trans le_one_two hq
  refine (quadratic_eval_power (succ p) hq hF hR split h hb sq hg.andE₁.andE₁).eqSymm.eqTrans ?_
  ipra_rw [norm_residue h hg] using [subst_coeffScale,subst_quadraticEval]
  exact (scalar_right_congr _ _ _ (two_digit_low _ _ _ _ r (pos h) (rem_lt _ _ (pos h)))).eqTrans
    (scaled_residue _ _ _ r (pos h) split)

theorem scaled_scalar_inverse (a N : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (S : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (inv : Γ ⊢[PRAAx] rem (a*N) p ≐ one) :
    let C := coeffScalar q F R S
    Γ ⊢[PRAAx] coeffScale q F t (coeffMul q F R S (C N) (C a)) ≐
      coeffScale q F t (coeffUnit q F R S) := by
  have r := le_trans le_one_two hq
  refine (scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ r hF).eqTrans
    (coeff_scalar_mul _ _ _ _ a N hq hF hR))).eqTrans ?_
  refine (scaled_residue _ _ _ r hp split).eqSymm.eqTrans ?_
  ipra_rw [inv,coeff_unit_one _ _ _ _ hq hF hR] using [subst_coeffScale]

variable [CoordinateCoefficients]

theorem quadratic_inverse_norm {k a : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g)
    (inv : Γ ⊢[PRAAx] rem (a * mixedNorm c (rem g p) (coef p g one)) p ≐ one) :
    let Z := quadraticEval (pw p k) F R S p B g
    Γ ⊢[PRAAx] inverseNormResidue p k F R S Z a (inverseNormError p k F R S Z a) := by
  have hq := le_trans (base h) (le_base_pw hk)
  have split := split_precision p k hk
  have norm := quadratic_eval_norm hq hF hR split h hb sq hg
  refine inverse_norm_of_scaled _ _ _ _ _ _ a (base h) hk hF hR ?_
  refine Prf.eqTrans ?_ (scaled_scalar_inverse _ _ hq hF hR S (pos h) split inv)
  exact scaled_product_congr _ _ _ _ _ _ _ (le_trans le_one_two hq) hF norm (.eqRefl _)

#print axioms quadratic_eval_norm
#print axioms scaled_scalar_inverse
#print axioms quadratic_inverse_norm

end LeanProofs.IPRA.Algebra.FiniteSeries
