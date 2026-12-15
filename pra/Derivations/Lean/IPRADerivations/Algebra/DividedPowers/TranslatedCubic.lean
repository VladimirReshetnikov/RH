import IPRADerivations.Algebra.DividedPowers.ClearedCubic
import IPRADerivations.Algebra.DividedPowers.TranslatedInitial
import IPRADerivations.Algebra.FiniteSeries.CubicCoefficients
import IPRADerivations.Algebra.FiniteSeries.CubicEvaluation
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization

/-! # Express translated X as a polynomial of translated Y

At precision p^k the program works entirely inside the coefficient
packet. The tangent of Y is p, so formal inversion of Y over this
packet would be unavailable. Instead, iterate the translated cubic
in the outer variable and evaluate it at Y. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Analysis.ExponentialScalar
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedX (p k D R S d a : PTm n) :=
  sequence readX (succ d) (clearedCurve p k D R S a (coeffZero (pw p k) D) d)
omit [Coefficients] in
ipra_subst translatedX [subst_sequence,subst_clearedCurve,subst_coeffZero,pw]

theorem translated_cubic_step [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let X := translatedX p k D R S d a
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] X ≐ cubicStep (pw p k) D R S (succ d) a Y X := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hD,hR] using
    [subst_translatedX,subst_translatedCoordinate,subst_cubicStep,subst_prime,pw]
  ipra_scope i sh Δ shifting [p,k,D,R,S,d,a]
  let q := pw p' k'
  let b := coeffZero q D'
  let C := clearedCurve p' k' D' R' S' a' b d'
  have pos := le_trans Common.one_le_two hq
  have hi' := Common.le_of_lt_succ hi
  have eq := cleared_cubic p' k' D' R' S' a' b d' i hp hq hD hR hi'
  refine (sequence_decode readX hi).eqTrans (Prf.eqTrans ?_
    (cubic_step_at q D' R' S' (succ d') a' C i readX readY hi).eqSymm)
  exact coeff_sub_of_add _ _ _ _ _ pos (cleared_x_normal _ _ _ _ _ _ _ _ _ pos hi')
    (cauchy_scale_one _ _ _ _ _ _ _ _ _ pos) eq.eqSymm

theorem translated_x_polynomial [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] translatedX p k D R S d a ≐ evalJet q D R S d (succ d) Y (cubicIteration q D R S d a d) := by
  have init := cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR
  refine eval_cubic _ _ _ _ _ _ _ _ hq hD hR hd
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
    (translated_coordinate_fixed _ _ _ _ _ _ _ hq hD hR) (jet_vanish_of_constant _ _ _ _ ?_)
    (translated_cubic_step _ _ _ _ _ _ _ hp hq hD hR)
  exact (sequence_decode readX (Common.lt_succ_of_le (zero_le d))).eqTrans (readX_row init)

#print axioms translated_cubic_step
#print axioms translated_x_polynomial

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
