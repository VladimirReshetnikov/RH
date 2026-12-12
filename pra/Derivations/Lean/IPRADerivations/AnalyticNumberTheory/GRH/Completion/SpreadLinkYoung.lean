import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramDeviation

/-! A natural weighted norm estimate for the deviation identity
X + h Y = b Z. The slack is b h times the squared norm of Y + Z. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point point_add point_mul point_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalL1 (raw_den_positive raw_represents nonnegative_of_representation)
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_multiply positive_natural)
open SpreadGramError (relation real_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def balance (b h x y z : PTm n) :=
  qsub (qmul (qadd b h) (qadd (qmul b z) (qmul h y))) x

ipra_subst balance

private theorem residual (x y z : PTm n)
    (e : Γ ⊢[PRAAx] qadd x y ≐ z) (w : PTm n) :
    Γ ⊢[PRAAx] qmul x w ≐ qmul (qsub z y) w := by
  ipra_rw [e.eqSymm] using [subst_qmul,subst_qsub]
  ipra_gauss_eq

private theorem product (x y z X Y Z : PTm n)
    (e : Γ ⊢[PRAAx] qadd x y ≐ z) (f : Γ ⊢[PRAAx] qadd X Y ≐ Z) :
    Γ ⊢[PRAAx] qmul X x ≐ qmul (qsub Z Y) (qsub z y) := by
  refine (residual _ _ _ f x).eqTrans ?_
  exact (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    ((residual _ _ _ e _).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))

private theorem expand (b h y z Y Z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul b h) (qmul (qadd y z) (qadd Y Z)) ≐
      balance b h (qmul (qsub (qmul b Z) (qmul h Y)) (qsub (qmul b z) (qmul h y)))
        (qmul Y y) (qmul Z z) := by
  unfold balance
  ipra_gauss_eq

private theorem replace (b h x X y z : PTm n) (e : Γ ⊢[PRAAx] x ≐ X) :
    Γ ⊢[PRAAx] balance b h x y z ≐ balance b h X y z := by
  ipra_rw [e] using [subst_balance]

theorem cell (b h x y z : PTm n)
    (e : Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint h) x y z) :
    Γ ⊢[PRAAx] positive (balance (naturalPoint b) (naturalPoint h)
      (qmul (point x) x) (qmul (point y) y) (qmul (point z) z)) := by
  have f : Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint h) (point x) (point y) (point z) := by
    unfold relation at *
    refine (qadd_congr (.eqRefl _)
      ((point_mul _ _).eqTrans (qmul_congr (real_natural h) (.eqRefl _))).eqSymm).eqTrans ?_
    exact (point_add _ _).eqSymm.eqTrans ((point_congr e).eqTrans
      ((point_mul _ _).eqTrans (qmul_congr (real_natural b) (.eqRefl _))))
  have hd := raw_den_positive (Γ := Γ) (qadd y z)
  have v := positive_embed _ (nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
    (GaussianRationalMetric.qnormSq_represents _ _ _ hd (raw_represents _)))
  have t := positive_congr ((actual_squared_norm _).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (point_add y z))) v
  unfold relation at e f
  have eq := product _ _ _ _ _ _ e f
  have a := expand (Γ := Γ) (naturalPoint b) (naturalPoint h) y z (point y) (point z)
  exact positive_congr (a.eqTrans (replace _ _ _ _ _ _ eq.eqSymm))
    (positive_multiply _ _ (positive_multiply _ _ (positive_natural b) (positive_natural h)) t)

#print axioms cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung
