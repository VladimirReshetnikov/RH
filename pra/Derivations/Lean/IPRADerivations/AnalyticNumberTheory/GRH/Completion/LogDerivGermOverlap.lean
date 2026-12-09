import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-!
# Chart overlap of the logarithmic-derivative germs at consecutive centres

Notation as in `LogDerivGermDisk`. The chart format of the finite continuation
(`FinitePolePilotTransfer.chartOverlap`) compares the germ `New` about the next centre with the
germ `Old` about the current one at the points `v/8` and `(4+v)/8`, `|v| ≤ 1`: the next centre is
the point `1/2` of the current chart, and both charts have the same scale.

Here the table about the next centre is the exact translation `nextTable P d = P(1/2 + ·)`
(`GaussianRationalTranslation.translated P d (1/2)`), so its value and its Horner derivative at
`w` are those of `P` at `1/2 + w` (`translation_evaluation`,
`PrimeRemainderChartDerivativeTransport.translated_derivative`). The two germs are
`logGerm P d K` and `logGerm (nextTable P d) d K`. Proved here:

* `next_cap`, `next_margin`: the cap on `|w| ≤ 2L+1` and the margin at `1/2` give the cap on
  `|w| ≤ 2L` and the margin at the centre of the translated table;
* `point_identity`: `1/2 + v/8 = (4+v)/8` as canonical codes;
* `log_deriv_overlap`: with the cap `|P| ≤ M` on `|w| ≤ 2L+1`, the margins `|P(0)| ≥ 1/D`,
  `|P(1/2)| ≥ 1/D`, the room `16·M·D ≤ E`, the reach `10/16 ≤ L/E` (both chart points
  `v/8`, `(4+v)/8` lie in the disks `|z| ≤ L/E` of their germs) and the precision
  `M·(2D)·2^(e+1) ≤ 2^(K+1)`,

      chartOverlap (logGerm (nextTable P d) d K) (logGerm P d K) e,

  i.e. `|G_new(v/8) - G_old((4+v)/8)| ≤ 2^-e` for `|v| ≤ 1`: each germ is within `2^-(e+1)` of
  `P'/P` at the same point `(4+v)/8` of the current chart;
* `log_deriv_overlap_of_margin`: the same with one margin `|P(w)| ≥ 1/D` on the disk
  `|w| ≤ 2L+1` covering both centres.

The margins are the input that encodes zero-freeness of `P` near both centres.

Not proved here: the cap, the margins, the room, the reach and the precision relation are
hypotheses (named arguments of `log_deriv_overlap`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono
  bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply
  subst_radiusPoint)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (lower lower_congr subst_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient subst_quotient)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr
  subst_translated)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderChartDerivativeTransport (translated_derivative)
open LogDerivGermPoint (centre logGerm subst_logGerm subst_centre)
open LogDerivGermDisk (germApproximation approximation_at germ_approximation diskMargin margin_at
  centre_margin subst_germApproximation subst_diskMargin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The next centre `1/2` in the current chart. -/
def half : PTm n := radiusPoint one two

/-- The table about the next centre: `P(1/2 + ·)`. -/
def nextTable (P d : PTm n) : PTm n := translated P d half

ipra_subst half
ipra_subst nextTable

theorem two_positive : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

theorem half_canonical : Γ ⊢[PRAAx] canonical (half : PTm n) :=
  GaussianRationalHorner.ofGaussian_canonical _ _ two_positive

/-! ## The table about the next centre -/

theorem cap_shrink (P L M : PTm n) (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) :
    Γ ⊢[PRAAx] diskCap P (two*L) one M one := by
  unfold diskCap
  ipra_enter [hw] with [cap] using [subst_diskCap]
  exact disk_cap_at _ _ _ _ _ _ cap (bounded_radius_mono_one (le_add_right _ one) hw)

theorem next_cap_point (P d L M w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) (hw : Γ ⊢[PRAAx] bounded w (two*L) one) :
    Γ ⊢[PRAAx] bounded (evaluate (nextTable P d) w) M one := by
  have pt0 := bounded_sum half w one two (two*L) one two_positive (le_refl one)
    (radius_bounded one two two_positive) hw
  have pt : Γ ⊢[PRAAx] bounded (qadd half w) (two*L+one) one :=
    bounded_radius_mono _ _ _ _ _ (positive_product two one two_positive (le_refl one)) (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring)) pt0
  exact bound_congr (translation_evaluation P d half w hP).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ cap pt)

theorem next_cap (P d L M : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) :
    Γ ⊢[PRAAx] diskCap (nextTable P d) (two*L) one M one := by
  unfold diskCap
  ipra_enter [hw] with [hP,cap] using [subst_length,subst_diskCap,subst_nextTable]
  exact next_cap_point _ _ _ _ (var 0) hP cap hw

theorem next_margin (P d D : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (margin : Γ ⊢[PRAAx] lower (evaluate P half) one D) :
    Γ ⊢[PRAAx] lower (centre (nextTable P d)) one D :=
  lower_congr ((evaluate_congr (.eqRefl P) (qadd_zero_right half half_canonical)).eqSymm.eqTrans
      (translation_evaluation P d half qzero hP).eqSymm) (.eqRefl _) (.eqRefl _) margin

/-! ## The chart points -/

/-- `1/2 + v/8 = (4+v)/8`. -/
theorem point_identity (v : PTm n) :
    Γ ⊢[PRAAx] qadd half (qmul (radiusPoint one (num 8)) v) ≐
      qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v) := by
  have scalar : Γ ⊢[PRAAx] qmul (radiusPoint one (num 8)) (radiusPoint (num 8) two) ≐ half :=
    (radius_multiply one (num 8) (num 8) two eight_positive two_positive).eqTrans
      ((radius_congr (.eqRefl _) (mul_comm (num 8) two)).eqTrans
        (GaussianEulerIncompleteFactorialDenominator.radius_rescale one two (num 8) two_positive
          eight_positive))
  exact ((qmul_add _ _ _).eqTrans (qadd_congr scalar (.eqRefl _))).eqSymm

theorem new_point_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) (num 10) (num 16) :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ one eight_positive (le_refl one))
    (le_of_eq_add (d := num 15) (by ipra_ring))
    (le_of_eq_add (d := num 64) (by ipra_ring))
    (bounded_product _ v one (num 8) one one eight_positive (le_refl one)
      (radius_bounded one (num 8) eight_positive) hv)

theorem old_point_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))
      (num 10) (num 16) := by
  have s := bounded_sum (radiusPoint (num 8) two) v (num 8) two one one two_positive (le_refl one)
    (radius_bounded (num 8) two two_positive) hv
  have p := bounded_product _ _ one (num 8) _ _ eight_positive
    (positive_product two one two_positive (le_refl one)) (radius_bounded one (num 8) eight_positive) s
  exact bounded_radius_mono _ _ _ _ _
    (positive_product _ _ eight_positive (positive_product two one two_positive (le_refl one)))
    (le_of_eq_add (d := num 15) (by ipra_ring))
    (le_of_eq_add (d := zero) (by ipra_ring)) p

/-! ## The overlap -/

theorem overlap_point (P d K L E e v : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hE : Γ ⊢[PRAAx] le one E)
    (reach : Γ ⊢[PRAAx] le (num 10*E) (L*num 16))
    (approxP : Γ ⊢[PRAAx] germApproximation (logGerm P d K) P L E (succ e))
    (approxQ : Γ ⊢[PRAAx] germApproximation (logGerm (nextTable P d) d K) (nextTable P d) L E
      (succ e))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (logGerm (nextTable P d) d K) (qmul (radiusPoint one (num 8)) v))
      (evaluate (logGerm P d K) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  let Q := nextTable P d
  let a := qmul (radiusPoint one (num 8)) v
  let b := qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := le_of_eq_add (d := num 15) (by ipra_ring)
  have ha : Γ ⊢[PRAAx] bounded a L E := bounded_radius_mono _ _ _ _ _ h16 hE reach (new_point_bound v hv)
  have hb : Γ ⊢[PRAAx] bounded b L E := bounded_radius_mono _ _ _ _ _ h16 hE reach (old_point_bound v hv)
  have ea := approximation_at _ _ _ _ _ a approxQ (qmul_canonical _ _) ha
  have eb := approximation_at _ _ _ _ _ b approxP (qmul_canonical _ _) hb
  have hpt : Γ ⊢[PRAAx] qadd half a ≐ b := point_identity v
  have dQ : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate Q a ≐
      GaussianRationalHornerDerivative.evaluate P b :=
    (translated_derivative P d half a hP hd).eqTrans
      (congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl _) (.eqRefl _) hpt)
  have vQ : Γ ⊢[PRAAx] evaluate Q a ≐ evaluate P b :=
    (translation_evaluation P d half a hP).eqTrans (evaluate_congr (.eqRefl P) hpt)
  have tQ : Γ ⊢[PRAAx] quotient (GaussianRationalHornerDerivative.evaluate Q a) (evaluate Q a) ≐
      quotient (GaussianRationalHornerDerivative.evaluate P b) (evaluate P b) := by
    ipra_congr (quotient (var 0) (var 1) : PTm 2) with [dQ, vQ]
  have s1 := distance_congr (.eqRefl _) tQ (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive _) ea)
  have tri := distance_triangle_same _ _ _ one one (unit (succ e)) (unit_positive _) s1 eb
  have double : Γ ⊢[PRAAx] pw two e*two ≐ (one+one)*pw two e+zero := by ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_of_eq_add (d := zero) ((one_mul _).eqTrans ((pw_succ two e).eqTrans double))) tri

/-- **The chart overlap of the logarithmic-derivative germs.** -/
theorem log_deriv_overlap (P d K L E M D e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one)
    (margin₀ : Γ ⊢[PRAAx] lower (centre P) one D)
    (margin₁ : Γ ⊢[PRAAx] lower (evaluate P half) one D)
    (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E) (reach : Γ ⊢[PRAAx] le (num 10*E) (L*num 16))
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit (succ e)) (unit (succ K))) :
    Γ ⊢[PRAAx] chartOverlap (logGerm (nextTable P d) d K) (logGerm P d K) e := by
  have hE1 : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hE
  have approxP := germ_approximation P d K L E M D (succ e) hP hd hL hD hE (cap_shrink P L M cap)
    margin₀ room prec
  have approxQ := germ_approximation (nextTable P d) d K L E M D (succ e) (translated_length P d half)
    hd hL hD hE (next_cap P d L M hP cap) (next_margin P d D hP margin₁) room prec
  unfold chartOverlap
  ipra_enter [hv] with [hP,hd,hE1,reach,approxP,approxQ] using [subst_length,
    subst_germApproximation,subst_logGerm,subst_nextTable,subst_half,subst_unit,subst_radiusPoint]
  exact overlap_point _ _ _ _ _ _ (var 0) hP hd hE1 reach approxP approxQ hv

/-- `log_deriv_overlap` with one margin `|P(w)| ≥ 1/D` on the disk `|w| ≤ 2L+1` covering both
centres. -/
theorem log_deriv_overlap_of_margin (P d K L E M D e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one)
    (margin : Γ ⊢[PRAAx] diskMargin P (two*L+one) one D)
    (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E) (reach : Γ ⊢[PRAAx] le (num 10*E) (L*num 16))
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit (succ e)) (unit (succ K))) :
    Γ ⊢[PRAAx] chartOverlap (logGerm (nextTable P d) d K) (logGerm P d K) e := by
  have atHalf : Γ ⊢[PRAAx] bounded (half : PTm n) (two*L+one) one :=
    bounded_radius_mono _ _ _ _ _ two_positive (le_refl one)
      (le_of_eq_add (d := num 4*L+one) (by ipra_ring)) (radius_bounded one two two_positive)
  exact log_deriv_overlap P d K L E M D e hP hd hL hD hE cap
    (centre_margin P (two*L+one) one D (le_refl one) margin)
    (margin_at P (two*L+one) one D half margin atHalf) room reach prec

#print axioms log_deriv_overlap
#print axioms log_deriv_overlap_of_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermOverlap
