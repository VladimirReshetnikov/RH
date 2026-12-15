import IPRADerivations.Algebra.DividedPowers.CurveParameter
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.FilteredCoordinate

/-! # Compute the outer rescaling polynomial in the filtered coordinate

Use the full cleared Y table as the original coordinate. Its entries
are reduced because each is obtained by scalar multiplication. The
generic inverse iteration therefore applies to an integral change
of coordinate on that very table. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedCoordinate (p k D R S d a : PTm n) :=
  sequence readY (succ d) (clearedCurve p k D R S a (coeffZero (pw p k) D) d)
omit [Coefficients] in
ipra_subst translatedCoordinate [subst_sequence,subst_clearedCurve,subst_coeffZero,pw]

theorem translated_coordinate_fixed [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (p k D R S d a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetAct q D R S (succ d) (coeffUnit q D R S) Y ≐ Y := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hD,hR] using
    [subst_jetAct,subst_coeffUnit,subst_translatedCoordinate,subst_sequence,subst_clearedCurve,subst_coeffZero,pw]
  ipra_scope i sh Δ shifting [p,k,D,R,S,d,a]
  let q := pw p' k'
  let Y := translatedCoordinate p' k' D' R' S' d' a'
  have norm := cleared_y_normal p' k' D' R' S' a' (coeffZero q D') d' i
    (le_trans Common.one_le_two hq) (Common.le_of_lt_succ hi)
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (MonicCoefficients.monic_unit_action q D' R' S' (entry Y i) hq hD hR).eqTrans ?_
  exact (scalar_right_congr _ _ _ (sequence_decode readY hi)).eqTrans
    (norm.eqTrans (sequence_decode readY hi).eqSymm)

theorem curve_coordinate_action [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (p k D I R S d a E P f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a)
        (coordinateGenerator (pw p k) D R S d E))
    (act : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) P (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) P T ≐
      evalJet q D R S d (succ d) T (coordinateAction q D R S d E f) := by
  let Y := translatedCoordinate p k D R S d a
  have init := cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  refine filtered_coordinate_action _ _ _ _ _ I Y E P f hq hD hR hd fix
    (jet_vanish_of_constant _ _ _ _ ?_) he change act
  exact (sequence_decode readY (Common.lt_succ_of_le (zero_le d))).eqTrans (readY_row init)

#print axioms translated_coordinate_fixed
#print axioms curve_coordinate_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
