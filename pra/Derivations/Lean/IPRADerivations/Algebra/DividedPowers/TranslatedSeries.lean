import IPRADerivations.Algebra.DividedPowers.ClearedCurve
import IPRADerivations.Algebra.DividedPowers.TranslatedDilation
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeries
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient

/-! # A normalized curve series with quadratic correction

Absorb the parameter X into the coefficients before taking a
ratio. No unit hypothesis on X is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def splitSeries (p k F R S d a h : PTm n) :=
  let q := pw p k
  let C := clearedCurve p k F R S a (coeffZero q F) d
  jetMul q F R S (succ d) (sequence readT (succ d) C) (quadraticSeries p k F R S d h)
omit [Coefficients] in
ipra_subst splitSeries [pw,subst_clearedCurve,subst_coeffZero,subst_jetMul,subst_sequence,
  subst_quadraticSeries]

def curveSeries (p k F R S X d a h : PTm n) :=
  jetRescale (pw p k) F R S (succ d) X (splitSeries p k F R S d a h)
omit [Coefficients] in
ipra_subst curveSeries [pw,subst_jetRescale,subst_splitSeries]

variable [ModularCoefficients]

theorem split_series_initial (p k F R S d a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a h) zero ≐ coeffUnit (pw p k) F R S := by
  have hN : Γ ⊢[PRAAx] lt zero (succ d) := Common.one_le_succ d
  refine jet_mul_unit_at_zero _ _ _ _ _ _ _ hq hF hR hN ?_
    (quadratic_series_initial _ _ _ _ _ _ _ hp hq hF hR)
  exact (sequence_decode readT hN).eqTrans
    (readT_row (cleared_curve_initial _ _ _ _ _ _ _ _ hp hq hF hR))

theorem curve_series_principal (p k F R S X d a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Principal ⟨pw p k, F, R, S, succ d, hq, hF, hR⟩ (curveSeries p k F R S X d a h) :=
  rescaled_principal _ _ _ _ X d _ hq hF hR
    (split_series_initial p k F R S d a h hp hq hF hR)

#print axioms subst_splitSeries
#print axioms subst_curveSeries
#print axioms split_series_initial
#print axioms curve_series_principal

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
