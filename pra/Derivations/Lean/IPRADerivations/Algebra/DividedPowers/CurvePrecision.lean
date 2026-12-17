import IPRADerivations.Algebra.DividedPowers.CurveMapModulus
import IPRADerivations.Algebra.DividedPowers.CurveCoordinate
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightPrecision
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Foundations.SequenceEntries

/-! # The translated coordinate and a curve action at a lower precision

Let `f` be a coefficient homomorphism from a packet modulo `p^k` to a packet
modulo `p^j`, `j ≤ k`, for example the reduction of a packet. The translated
coordinate of a curve is cleared by the weights `p^i / i!` taken modulo the
precision, so it is not literally preserved by a map of packets. It is
preserved all the same (`translated_coordinate_precision`):

  `f(Y at precision k, curve a) = Y at precision j, curve f(a)`.

The entry of index `i` is the weight times row `i` of the curve history. The
history is transported by `curve_map_prefix_modulus`, and the two weights are
congruent modulo `p^j` (`weight_precision`).

Consequently an action `Y(Pt) = g(Y)` at precision `k` gives the action
`Y(f(P) t) = f(g)(Y)` at precision `j` (`realization_precision`), by
`jet_map_rescale` and `jet_map_eval`. The length of the series is unchanged;
`CurveActionRestriction` shortens it. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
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

private theorem scale_weight_congr (q F A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

private theorem coordinate_row (p k D R S d a i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (translatedCoordinate p k D R S d a) i ≐
      coeffScale (pw p k) D (weight p k (i+i) i)
        (inst2 readY i (curveHistory (pw p k) D R S a (coeffZero (pw p k) D) d)) := by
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

variable [ModularCoefficients]

/-- Entry by entry: a coefficient map from precision `k` to precision `j ≤ k` sends the translated
coordinate of the curve `a` to that of the curve `f(a)`. -/
theorem translated_coordinate_precision_at (f : PTm 2) (p j k D R S J r s x d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hQ : Γ ⊢[PRAAx] le two (pw p j))
    (hpred : Γ ⊢[PRAAx] rem (pred (pw p k)) (pw p j) ≐ pred (pw p j))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p j) J))
    (h : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p j) J r s x)
    (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] inst2 f (entry (translatedCoordinate p k D R S d a) i) x ≐
      entry (translatedCoordinate p j J r s d (inst2 f a x)) i := by
  let q := pw p k
  let Q := pw p j
  let Hk := curveHistory q D R S a (coeffZero q D) d
  let Hj := curveHistory Q J r s (inst2 f a x) (coeffZero Q J) d
  let wk := weight p k (i+i) i
  let wj := weight p j (i+i) i
  have pos : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq
  have posQ : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have ea : Γ ⊢[PRAAx] curveEquations q D R S a (coeffZero q D) d Hk :=
    curve_history_equations q D R S a (coeffZero q D) d
  have eb : Γ ⊢[PRAAx] curveEquations Q J r s (inst2 f a x) (coeffZero Q J) d Hj :=
    curve_history_equations Q J r s (inst2 f a x) (coeffZero Q J) d
  have rows : Γ ⊢[PRAAx] curveMappedThrough f x Hk Hj d :=
    curve_map_prefix_modulus hq hQ hpred hD hR hJ hr h ea eb
  have row : Γ ⊢[PRAAx] inst2 f (inst2 readY i Hk) x ≐ inst2 readY i Hj :=
    (curve_mapped_at rows hi).andE₂
  have scale : Γ ⊢[PRAAx] inst2 f (coeffScale q D wk (inst2 readY i Hk)) x ≐
      coeffScale Q J wk (inst2 readY i Hj) :=
    coeff_map_scale_modulus f q Q D R S J r s x wk _ _ pos posQ h
      (curve_y_normal hq hD hR ea hi) (curve_y_normal hQ hJ hr eb hi) row
  have wprec : Γ ⊢[PRAAx] rem wk Q ≐ rem wj Q :=
    weight_precision p j k (i+i) i hp hjk (le_refl (i+i))
  have change : Γ ⊢[PRAAx] coeffScale Q J wk (inst2 readY i Hj) ≐ coeffScale Q J wj (inst2 readY i Hj) :=
    (coeff_scale_rem Q J wk _ posQ).eqTrans
      ((scale_weight_congr Q J _ wprec).eqTrans (coeff_scale_rem Q J wj _ posQ).eqSymm)
  exact (congrInst2 f (coordinate_row p k D R S d a i hi) (.eqRefl x)).eqTrans
    (scale.eqTrans (change.eqTrans (coordinate_row p j J r s d (inst2 f a x) i hi).eqSymm))

/-- A coefficient map from precision `k` to precision `j ≤ k` sends the translated coordinate of
the curve `a` to the translated coordinate of the curve `f(a)`. -/
theorem translated_coordinate_precision (f : PTm 2) (p j k D R S J r s x d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hQ : Γ ⊢[PRAAx] le two (pw p j))
    (hpred : Γ ⊢[PRAAx] rem (pred (pw p k)) (pw p j) ≐ pred (pw p j))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p j) J))
    (h : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p j) J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (translatedCoordinate p k D R S d a) ≐
      translatedCoordinate p j J r s d (inst2 f a x) := by
  have agree : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      entry (Syn.shift (jetMap f (succ d) x (translatedCoordinate p k D R S d a))) (var 0) ≐
        entry (Syn.shift (translatedCoordinate p j J r s d (inst2 f a x))) (var 0)) := by
    ipra_enter [hi] with [hp,hjk,hq,hQ,hpred,hD,hR,hJ,hr,h] using
      [subst_prime,subst_coeffHom,subst_jetMap,subst_translatedCoordinate,subst_inst2,pw]
    exact (jet_map_at f _ _ _ _ hi).eqTrans
      (translated_coordinate_precision_at f _ _ _ _ _ _ _ _ _ _ _ _ _ hp hjk hq hQ hpred hD hR hJ hr h
        (Common.le_of_lt_succ hi))
  exact sequence_eq_of_entries (jetMapBody f) readY (succ d) _ _ agree

/-- An action `Y(Pt) = g(Y)` at precision `k` gives the action of `f(P)` with the series `f(g)` at
precision `j ≤ k`, on the curve `f(a)`. -/
theorem realization_precision (f : PTm 2) (p j k D R S J r s x d a P g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hQ : Γ ⊢[PRAAx] le two (pw p j))
    (hpred : Γ ⊢[PRAAx] rem (pred (pw p k)) (pw p j) ≐ pred (pw p j))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p j) J))
    (h : Γ ⊢[PRAAx] coeffHom f (pw p k) D R S (pw p j) J r s x)
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) P (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g) :
    Γ ⊢[PRAAx] jetRescale (pw p j) J r s (succ d) (inst2 f P x)
        (translatedCoordinate p j J r s d (inst2 f a x)) ≐
      evalJet (pw p j) J r s d (succ d) (translatedCoordinate p j J r s d (inst2 f a x))
        (jetMap f (succ d) x g) := by
  have coord := translated_coordinate_precision f p j k D R S J r s x d a hp hjk hq hQ hpred hD hR hJ hr h
  have left := jet_map_rescale f (pw p k) D R S (pw p j) J r s x (succ d) P
    (translatedCoordinate p k D R S d a) h
  have right := jet_map_eval f (pw p k) D R S (pw p j) J r s x d (succ d)
    (translatedCoordinate p k D R S d a) g h
  have both := left.eqSymm.eqTrans ((jet_map_congr f _ _ real).eqTrans right)
  ipra_rw [coord] at both using [subst_jetRescale,subst_evalJet]
  exact both

#print axioms translated_coordinate_precision_at
#print axioms translated_coordinate_precision
#print axioms realization_precision

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
