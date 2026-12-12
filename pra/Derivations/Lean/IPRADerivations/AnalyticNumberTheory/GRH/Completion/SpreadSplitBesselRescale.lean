import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDilation

/-! A table of J copies of the same squared norm after restriction
has cost at most the original table. Cancel the multiplicity and
charge the square of the coefficient against the original saving. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_natural positive_multiply positive_add)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGramError (sub_congr)
open SpreadClassMass (price pay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem price_drop (w D x y : PTm n) (h : Γ ⊢[PRAAx] price w D x)
    (e : Γ ⊢[PRAAx] positive (qsub x y)) : Γ ⊢[PRAAx] price w D y := by
  refine positive_congr ?_ (positive_add _ _ h (positive_multiply _ _ (positive_natural D) e))
  ipra_gauss_eq

private theorem distribute (c w D J x : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint c) (qsub (naturalPoint w)
        (qmul (naturalPoint D) (qmul (naturalPoint J) x))) ≐
      qsub (naturalPoint (c*w)) (qmul (naturalPoint (D*J)) (qmul (naturalPoint c) x)) := by
  refine Prf.eqTrans ?_ (sub_congr (natural_point_mul c w)
    (qmul_congr (natural_point_mul D J) (.eqRefl _)))
  ipra_gauss_eq

theorem rescale (d J D K x y : PTm n) (hj : Γ ⊢[PRAAx] le one J)
    (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] le (K*K) D)
    (h : Γ ⊢[PRAAx] price (J*d) D x)
    (e : Γ ⊢[PRAAx] x ≐ qmul (naturalPoint J) y) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (qmul (naturalPoint (K*K)) y)) := by
  have a := positive_congr (sub_congr (.eqRefl _) (qmul_congr (.eqRefl _) e)) h
  have p := positive_congr (distribute (K*K) _ _ _ _)
    (positive_multiply _ _ (positive_natural _) a)
  exact pay _ _ _ _ (Common.one_le_mul _ _ hd hj) (qmul_canonical _ _) p
    (by ipra_le (𝔞 J*𝔞 d)*sl fit)

#print axioms price_drop
#print axioms rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
