import IPRADerivations.Analysis.Polynomials.Translation.ChartOverlap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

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
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalTranslation (translated translated_length translation_evaluation)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderChartDerivativeTransport (translated_derivative)
open LogDerivGermPoint (centre logGerm subst_logGerm)
open LogDerivGermDisk (germApproximation approximation_at germ_approximation diskMargin margin_at
  centre_margin subst_germApproximation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export ChartOverlap
  (half nextTable subst_half subst_nextTable two_positive eight_positive half_canonical
   cap_shrink next_cap_point next_cap point_identity new_point_bound old_point_bound)

theorem next_margin (P d D : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (margin : Γ ⊢[PRAAx] lower (evaluate P half) one D) :
    Γ ⊢[PRAAx] lower (centre (nextTable P d)) one D := by
  ipra_rw [translation_evaluation P d half qzero hP, GaussianReciprocalHorner.qadd_zero_right half half_canonical]
    using [centre, nextTable]
  exact margin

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
  have ea := approximation_at _ _ _ _ _ a approxQ (qmul_canonical _ _)
    (by ipra_radius_mono (new_point_bound v hv) : Γ ⊢[PRAAx] bounded a L E)
  have eb := approximation_at _ _ _ _ _ b approxP (qmul_canonical _ _)
    (by ipra_radius_mono (old_point_bound v hv) : Γ ⊢[PRAAx] bounded b L E)
  have hpt : Γ ⊢[PRAAx] quotient (GaussianRationalHornerDerivative.evaluate Q a) (evaluate Q a) ≐
      quotient (GaussianRationalHornerDerivative.evaluate P b) (evaluate P b) := by
    dsimp only [Q]
    unfold nextTable
    ipra_rw [translated_derivative P d half a hP hd, translation_evaluation P d half a hP, point_identity v]
  have htri : Γ ⊢[PRAAx] distanceBounded (evaluate (logGerm Q d K) a) (evaluate (logGerm P d K) b)
      (one+one) (unit (succ e)) := by
    ipra_metric_chain [ea, hpt, eb]
  ipra_radius_mono htri with [pw_succ two e] using [unit]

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
  refine log_deriv_overlap P d K L E M D e hP hd hL hD hE cap
    (centre_margin P (two*L+one) one D (le_refl one) margin)
    (margin_at P (two*L+one) one D half margin ?_) room reach prec
  ipra_radius_mono (radius_bounded one two two_positive)

#print axioms log_deriv_overlap
#print axioms log_deriv_overlap_of_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermOverlap
