import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitRestriction

/-! Price the undivided Bessel remainder against the squared integer allowance. Denominator cancellation takes place in the positive cone via the norm of the inverse and does not assume canonical input matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply subst_positive)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadPairingPositive (norm_positive)
open SpreadGramError (normalized unitFraction real_fraction sub_congr)
open SpreadMatrixCompression (energy subst_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem clear_normalized (b t x u : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] normalized b one x u ≐ qmul (naturalPoint t) (normalized b t x u) := by
  have h : Γ ⊢[PRAAx] le one one := le_refl _
  unfold normalized naturalPoint unitFraction
  ipra_gauss_eq with [ht,h]

theorem clear_remainders (A U : PTm 2) (K d b t a z : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] dilation (remainders A U K d b one a z) (remainders A U K d b t a z) K (d*d) t := by
  unfold dilation scaled_row
  ipra_enter [hi,hj] with [ht] using [subst_cell,subst_remainders,
    GaussianRationalHorner.subst_qmul,subst_naturalPoint]
  exact (errors_at A U _ _ _ _ _ _ _ _ hi hj).eqTrans ((clear_normalized _ _ _ _ ht).eqTrans
    (qmul_congr (.eqRefl _) (errors_at A U _ _ _ _ _ _ _ _ hi hj).eqSymm))

private theorem cancel_norm (x y t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qmul (qmul (unitFraction t) (unitFraction t))
      (qsub (qmul (qmul (naturalPoint t) (naturalPoint t)) x)
        (qmul (qmul (naturalPoint t) (naturalPoint t)) y)) ≐ qsub x y := by
  unfold unitFraction naturalPoint
  ipra_gauss_eq with [ht]

theorem cancel_price (t u x : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (t*t*u)) (qmul (naturalPoint (t*t)) x))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint u) x) := by
  have a := (natural_point_mul (Γ := Γ) (t*t) u).eqSymm.eqTrans
    (qmul_congr (natural_point_mul t t).eqSymm (.eqRefl _))
  have b := qmul_congr (natural_point_mul (Γ := Γ) t t).eqSymm (Prf.eqRefl x)
  have f := positive_congr (qmul_congr (.eqRefl _) (real_fraction t ht)) (norm_positive _)
  exact positive_congr (cancel_norm _ _ _ ht)
    (positive_multiply _ _ f (positive_congr (sub_congr a b) h))

theorem price_dilation (A B M N t u : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (e : Γ ⊢[PRAAx] dilation A B M N t)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (t*t*u)) (energy A M N))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint u) (energy B M N)) := by
  exact cancel_price t u _ ht (positive_congr (sub_congr (.eqRefl _)
    (dilation_energy _ _ _ _ _ e)) h)

def rawRegion (A U : PTm 2) (J L d b t a z : PTm n) :=
  positive (qsub (naturalPoint (t*t*(J*d))) (energy (remainders A U (J+L) d b one a z) (J+L) (d*d)))
ipra_subst rawRegion

theorem region_of_raw (A U : PTm 2) (J L d b t a z : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (h : Γ ⊢[PRAAx] rawRegion A U J L d b t a z) :
    Γ ⊢[PRAAx] region A U J L d b t a z :=
  price_dilation _ _ _ _ t (J*d) ht (clear_remainders A U (J+L) d b t a z ht) h

#print axioms clear_remainders
#print axioms cancel_price
#print axioms price_dilation
#print axioms region_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
