import IPRADerivations.Algebra.DividedPowers.TranslatedInitial
import IPRADerivations.Algebra.DividedPowers.CurveHistoryPrefix
import IPRADerivations.Algebra.DividedPowers.TranslatedFrobeniusAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationExtraTerms
import IPRADerivations.Foundations.SequenceEntries

/-! # Restriction of a curve action to a shorter length

The translated coordinate `Y` of a curve at length `d` is the prefix of the one
at any longer length (`translated_coordinate_through`): its entry of index `i`
is a scalar multiple of row `i` of the curve history, and histories agree on
prefixes.

Consequently an action `Y(Pt) = f(Y)` proved through a length `d + t` holds
through the length `d`, at the same modulus (`realization_shorter`), and so do
the vanishing and leading conditions on the reduced series. Together:
`curve_action_shorter` restricts `projectedCurveAction` from `d + t` to `d`.

The modulus `p^k` is not changed. A criterion that ties the modulus to the
length needs in addition a reduction of the precision, which is not done here. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem history_y_at (q F R S a b d e i : PTm n)
    (he : Γ ⊢[PRAAx] le e d) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] inst2 readY i (curveHistory q F R S a b d) ≐ inst2 readY i (curveHistory q F R S a b e) := by
  have rows := readY_through (curve_history_through q F R S a b d e he)
  ipra_elim rows at i with [hi] using [subst_inst2]

private theorem coordinate_entry (p k D R S d a i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (translatedCoordinate p k D R S d a) i ≐
      coeffScale (pw p k) D (weight p k (i+i) i)
        (inst2 readY i (curveHistory (pw p k) D R S a (coeffZero (pw p k) D) d)) :=
  by
  let q := pw p k
  let H := curveHistory q D R S a (coeffZero q D) d
  let w := weight p k (i+i) i
  have row : Γ ⊢[PRAAx] entry (derivativeRows p k D d H) i ≐
      curveRow (coeffScale q D w (inst2 readX i H)) (coeffScale q D w (inst2 readY i H))
        (coeffScale q D w (inst2 readV i H)) (coeffScale q D w (inst2 readT i H)) :=
    derivative_row_at p k D d H i hi
  have read : Γ ⊢[PRAAx] inst2 readY i (derivativeRows p k D d H) ≐
      coeffScale q D w (inst2 readY i H) := readY_row row
  have dec : Γ ⊢[PRAAx] entry (sequence readY (succ d) (derivativeRows p k D d H)) i ≐
      inst2 readY i (derivativeRows p k D d H) := sequence_decode readY (Common.lt_succ_of_le hi)
  exact dec.eqTrans read

/-- The entries of the translated coordinate do not depend on the length. -/
theorem translated_coordinate_at_length (p k D R S d e a i : PTm n)
    (he : Γ ⊢[PRAAx] le e d) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] entry (translatedCoordinate p k D R S d a) i ≐
      entry (translatedCoordinate p k D R S e a) i :=
  (coordinate_entry p k D R S d a i (le_trans hi he)).eqTrans
    ((scalar_right_congr _ _ _ (history_y_at _ _ _ _ _ _ d e i he hi)).eqTrans
      (coordinate_entry p k D R S e a i hi).eqSymm)

/-- The translated coordinate at length `e ≤ d` is the prefix of the one at length `d`. -/
theorem translated_coordinate_through (p k D R S d e a : PTm n) (he : Γ ⊢[PRAAx] le e d) :
    Γ ⊢[PRAAx] sameThrough (translatedCoordinate p k D R S d a) (translatedCoordinate p k D R S e a) e := by
  unfold sameThrough
  ipra_enter [hi] with [he] using [subst_translatedCoordinate]
  exact translated_coordinate_at_length _ _ _ _ _ _ _ _ _ he hi

variable [ModularCoefficients] [CoordinateCoefficients]

private theorem realization_entry (p k D R S d t a P f i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ (d+t)) P (translatedCoordinate p k D R S (d+t) a) ≐
      evalJet (pw p k) D R S (d+t) (succ (d+t)) (translatedCoordinate p k D R S (d+t) a) f)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] entry (jetRescale (pw p k) D R S (succ d) P (translatedCoordinate p k D R S d a)) i ≐
      entry (evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f) i := by
  have hid := Common.le_of_lt_succ hi
  have hdt : Γ ⊢[PRAAx] le d (d+t) := le_add_right d t
  have live : Γ ⊢[PRAAx] lt i (succ (d+t)) := Common.lt_succ_of_le (le_trans hid hdt)
  have coord := translated_coordinate_at_length p k D R S (d+t) d a i hdt hid
  have init := (translated_coordinate_initial p k D R S (d+t) a hp hq hD hR (le_trans hd hdt)).andE₁
  have short := eval_jet_shorter (pw p k) D R S d t (succ (d+t)) (succ d)
    (translatedCoordinate p k D R S (d+t) a) (translatedCoordinate p k D R S d a) f d
    (le_trans Common.one_le_two hq) init (Common.lt_succ_of_le hdt) (Common.lt_succ_of_le (le_refl d))
    (le_refl d) (translated_coordinate_through p k D R S (d+t) d a hdt)
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) coord.eqSymm).eqTrans ?_
  refine (jet_rescale_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans ?_
  exact (entry_congr h (.eqRefl i)).eqTrans (same_through_at short hid)

/-- An action `Y(Pt) = f(Y)` proved through the length `d + t` holds through the length `d`. -/
theorem realization_shorter (p k D R S d t a P f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ (d+t)) P (translatedCoordinate p k D R S (d+t) a) ≐
      evalJet (pw p k) D R S (d+t) (succ (d+t)) (translatedCoordinate p k D R S (d+t) a) f) :
    Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) P (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f := by
  have agree : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      entry (Syn.shift (jetRescale (pw p k) D R S (succ d) P (translatedCoordinate p k D R S d a))) (var 0) ≐
        entry (Syn.shift (evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f))
          (var 0)) := by
    ipra_enter [hi] with [hp,hq,hD,hR,hd,h] using
      [subst_prime,subst_jetRescale,subst_evalJet,subst_translatedCoordinate,pw]
    exact realization_entry _ _ _ _ _ _ _ _ _ _ _ hp hq hD hR hd h hi
  exact LeanProofs.IPRA.Foundations.SequenceComposition.sequence_eq_of_entries jetRescaleBody
    (jetSumBody (taylorBody jetEntry)) (succ d) _ _ agree

omit [ModularCoefficients] [CoordinateCoefficients] in
private theorem project_entry_shorter (p J d t f I i : PTm n)
    (van : Γ ⊢[PRAAx] jetVanish p J (succ (d+t)) (projectJet p J (succ (d+t)) f) (succ I))
    (hi : Γ ⊢[PRAAx] lt i (succ d)) (hs : Γ ⊢[PRAAx] lt i (succ I)) :
    Γ ⊢[PRAAx] entry (projectJet p J (succ d) f) i ≐ coeffZero p J :=
  have live : Γ ⊢[PRAAx] lt i (succ (d+t)) :=
    lt_of_lt_of_le hi (Common.succ_le_succ (le_add_right d t))
  (project_jet_at p J (succ d) f i hi).eqTrans
    ((project_jet_at p J (succ (d+t)) f i live).eqSymm.eqTrans
      (jet_vanish_at p J (succ (d+t)) _ (succ I) i van live hs))

omit [ModularCoefficients] [CoordinateCoefficients] in
private theorem project_vanish_shorter (p J d t f I : PTm n)
    (van : Γ ⊢[PRAAx] jetVanish p J (succ (d+t)) (projectJet p J (succ (d+t)) f) (succ I)) :
    Γ ⊢[PRAAx] jetVanish p J (succ d) (projectJet p J (succ d) f) (succ I) := by
  unfold jetVanish
  ipra_enter [hi,hs] with [van] using [subst_jetVanish,subst_projectJet]
  exact project_entry_shorter _ _ _ _ _ _ _ van hi hs

/-- Restriction of a curve action from the length `d + t` to the length `d`, at the same modulus. -/
theorem curve_action_shorter (p k D I J R S U T d t a P b f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T (d+t) a P b f) :
    Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a P b f := by
  unfold projectedCurveAction at h ⊢
  dsimp only at h ⊢
  refine .andI (realization_shorter p k D R S d t a P f hp hq hD hR hd h.andE₁) (.impI ?_)
  have hlt : (lt (succ I) (succ d) :: Γ) ⊢[PRAAx] lt (succ I) (succ d) := Prf.hyp0
  have long : (lt (succ I) (succ d) :: Γ) ⊢[PRAAx] lt (succ I) (succ (d+t)) :=
    lt_of_lt_of_le hlt (Common.succ_le_succ (le_add_right d t))
  have both := h.andE₂.wk.impE long
  exact .andI (project_vanish_shorter p J d t f I both.andE₁)
    ((project_jet_at p J (succ d) f (succ I) hlt).eqTrans
      ((project_jet_at p J (succ (d+t)) f (succ I) long).eqSymm.eqTrans both.andE₂))

#print axioms translated_coordinate_at_length
#print axioms translated_coordinate_through
#print axioms realization_shorter
#print axioms curve_action_shorter

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
