import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermCauchy
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality

/-!
# An object-level germ of the logarithmic derivative of a table on a disk

Let `P` be a coefficient table of length `d+1`, `d ≥ 1` (descending coefficients; in the
application a Taylor table of an L-function in a chart about a rational real centre), `P'` its
Horner derivative and `logGerm P d K` the germ table of `LogDerivGermPoint` (the truncated
geometric series of `1/P` about `1/P(0)`, times the table of `P'`). Suppose, for integers
`L ≥ 1`, `E ≥ 2`, `M`, `D ≥ 1`, `K`, `k`:

* the cap      `|P(w)| ≤ M` on the disk `|w| ≤ 2L`            (`diskCap P (2L) 1 M 1`);
* the margin   `|P(0)| ≥ 1/D` at the centre                     (`lower (centre P) 1 D`);
* the room     `16·M·D ≤ E`;
* the precision `M·(2D)·2^k ≤ 2^(K+1)`.

Then on the disk `|z| ≤ L/E` (radius ratio `(L/E)/(2L) = 1/(2E) ≤ 1/(32·M·D)` against the capped
disk) the germ `G = logGerm P d K`, of degree `germDegree d K = (d-1) + K·d` with canonical
coefficients, satisfies (`log_deriv_germ`)

    |P'(z)/P(z) - G(z)| ≤ 2^-k   for every canonical `z` with `|z| ≤ L/E`  (`germApproximation`),
    |G(w)| ≤ 2·M·D + 1          for every `w` with `|w| ≤ L/E`             (`diskCap G L E _ 1`).

Precision bookkeeping. On the disk: `|P'| ≤ M` (`LogDerivGermCauchy.disk_slope`),
`|P - P(0)| ≤ 8M/E ≤ 1/(2D)` (`disk_increment` and the room), hence `|P| ≥ 1/(2D)` and the defect
`|1 - P/P(0)| ≤ 1/2`; the germ error is `M·(2D)/2^(K+1)`. So `K + 1 ≥ k + log₂(2·M·D)` geometric
terms suffice, and the degree is `(d-1) + K·d`.

The margin `|P(0)| ≥ 1/D` is the input that encodes zero-freeness near the centre: with the room it
keeps `P` within `|P(0)|/2` of `P(0)` on the disk, so `P` has no zero there and `P'/P` is the
logarithmic derivative of a zero-free function. `log_deriv_germ_of_margin` takes instead a margin
`|P(w)| ≥ 1/D` on a disk `|w| ≤ R/S` (the form a certificate gives) and uses it at `w = 0`.

Not proved here: the cap, the margin, the room and the precision relation are hypotheses (named
arguments `cap`, `margin`, `room`, `prec`, plus `hP`, `hd`, `hL`, `hD`, `hE`). The approximation is
stated at canonical points; the cap at all points.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate positive_product qadd qadd_canonical qmul qzero
  subst_canonical)
open GaussianRationalLowerBounds (lower inverse_bound subst_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient subst_quotient)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_sum)
open GaussianRationalSyntheticDivision (qzero_add qzero_canonical)
open GaussianMonicResidualRadius (zero_bounded)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open LogDerivGermPoint (centre germDegree logGerm germ_length germ_coefficients centred_error
  centred_guard subst_logGerm subst_centre)
open LogDerivGermCauchy (disk_slope disk_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The statements -/

/-- `|P'(z)/P(z) - G(z)| ≤ 2^-k` for every canonical `z` with `|z| ≤ R/S`. -/
def germApproximation (G P R S k : PTm n) : Fm PTm n := .all
  (canonical (var 0) ⟶ bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate (Syn.shift P) (var 0))
        (evaluate (Syn.shift P) (var 0)))
      (evaluate (Syn.shift G) (var 0)) one (unit (Syn.shift k)))
ipra_subst germApproximation [Syn.shift_subst,Syn.subst_shift]

theorem approximation_at (G P R S k z : PTm n) (h : Γ ⊢[PRAAx] germApproximation G P R S k)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z R S) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate P z) (evaluate P z))
      (evaluate G z) one (unit k) := by
  ipra_elim h at z with [hc,hz] using [germApproximation]

/-- `|P(w)| ≥ 1/D` for every `w` with `|w| ≤ R/S`. -/
def diskMargin (P R S D : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶ lower (evaluate (Syn.shift P) (var 0)) one (Syn.shift D))
ipra_subst diskMargin [Syn.shift_subst,Syn.subst_shift]

theorem margin_at (P R S D w : PTm n) (h : Γ ⊢[PRAAx] diskMargin P R S D)
    (hw : Γ ⊢[PRAAx] bounded w R S) : Γ ⊢[PRAAx] lower (evaluate P w) one D := by
  ipra_elim h at w with [hw] using [diskMargin]

/-- A margin on a disk gives the margin at the centre. -/
theorem centre_margin (P R S D : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] diskMargin P R S D) : Γ ⊢[PRAAx] lower (centre P) one D :=
  margin_at P R S D qzero h
    (bounded_radius_mono _ zero one R S (le_refl one) hS
      (le_of_eq_add (d := R*one) (by ipra_ring)) (zero_bounded zero one (le_refl one)))

/-! ## One point of the disk -/

theorem germ_point (P d K L E M D k z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K)))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z L E) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate P z) (evaluate P z))
      (evaluate (logGerm P d K) z) one (unit k) := by
  have hE1 : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hE
  have inc := disk_increment P d L E M z hP hL hE cap hz hc
  have slope := disk_slope P d L E M z hP hd hL hE1 cap hz
  have pay : Γ ⊢[PRAAx] le (two*((num 8*M)*D)) E := le_congr (by ipra_ring) (.eqRefl _) room
  have err := centred_error P d K z D (num 8*M) E M hP hd hD hE1 margin inc pay slope
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec) err

/-- The guard on the disk: `|P(z)| ≥ 1/(2D)`. -/
theorem guard_point (P d L E M D z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z L E) :
    Γ ⊢[PRAAx] lower (evaluate P z) one (two*D) :=
  centred_guard P z D (num 8*M) E hD (le_trans Common.one_le_two hE) margin
    (disk_increment P d L E M z hP hL hE cap hz hc) (le_congr (by ipra_ring) (.eqRefl _) room)

/-- The cap of the germ at a canonical point of the disk: `|G(z)| ≤ 1 + M·(2D)`. -/
theorem germ_cap_point (P d K L E M D k z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K)))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z L E) :
    Γ ⊢[PRAAx] bounded (evaluate (logGerm P d K) z) (one+M*(two*D)) one := by
  have hE1 : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hE
  have h2D := positive_product two D Common.one_le_two hD
  have near := germ_point P d K L E M D k z hP hd hL hD hE cap margin room prec hc hz
  have near1 := distance_radius_mono _ _ _ _ one one (unit_positive k) (le_refl one)
    (le_congr (one_mul one).eqSymm (one_mul _).eqSymm (unit_positive k)) near
  have value : Γ ⊢[PRAAx] bounded (quotient (GaussianRationalHornerDerivative.evaluate P z)
      (evaluate P z)) (M*(two*D)) one :=
    bounded_product_one (disk_slope P d L E M z hP hd hL hE1 cap hz)
      (inverse_bound _ one (two*D) (le_refl one) h2D
        (guard_point P d L E M D z hP hL hD hE cap margin room hc hz))
  exact norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) near1) value

/-! ## The disk -/

theorem germ_approximation (P d K L E M D k : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K))) :
    Γ ⊢[PRAAx] germApproximation (logGerm P d K) P L E k := by
  unfold germApproximation
  ipra_enter [hc,hz] with [hP,hd,hL,hD,hE,cap,margin,room,prec] using [subst_length,subst_diskCap,
    subst_lower,subst_centre,subst_unit,subst_logGerm]
  exact germ_point _ _ _ _ _ _ _ _ (var 0) hP hd hL hD hE cap margin room prec hc hz

/-- The cap of the germ at an arbitrary code `w` of the disk, through its canonical recoding
`0 + w`. -/
theorem germ_cap_any (P d K L E M D k w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K)))
    (hw : Γ ⊢[PRAAx] bounded w L E) :
    Γ ⊢[PRAAx] bounded (evaluate (logGerm P d K) w) (one+M*(two*D)) one := by
  have hE1 : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hE
  let w' := qadd qzero w
  have cw : Γ ⊢[PRAAx] canonical w' := qadd_canonical qzero w
  have bw : Γ ⊢[PRAAx] bounded w' L E :=
    bounded_radius_mono _ _ _ _ _ (positive_product one E (le_refl one) hE1) hE1
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl (L*E)))
      (bounded_sum qzero w zero one L E (le_refl one) hE1 (zero_bounded zero one (le_refl one)) hw)
  have same : Γ ⊢[PRAAx] evaluate (logGerm P d K) w ≐ evaluate (logGerm P d K) w' :=
    GaussianRationalValueEquality.evaluation_query_proper _ w w' (qzero_add w' cw).eqSymm
  exact bound_congr same.eqSymm (.eqRefl _) (.eqRefl _)
    (germ_cap_point P d K L E M D k w' hP hd hL hD hE cap margin room prec cw bw)

theorem germ_disk_cap (P d K L E M D k : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K))) :
    Γ ⊢[PRAAx] diskCap (logGerm P d K) L E (one+M*(two*D)) one := by
  unfold diskCap
  ipra_enter [hw] with [hP,hd,hL,hD,hE,cap,margin,room,prec] using [subst_length,subst_diskCap,
    subst_lower,subst_centre,subst_unit,subst_logGerm]
  exact germ_cap_any _ _ _ _ _ _ _ _ (var 0) hP hd hL hD hE cap margin room prec hw

/-- **The germ of the logarithmic derivative.** Under the cap on `|w| ≤ 2L`, the margin at the
centre, the room `16·M·D ≤ E` and the precision `M·(2D)·2^k ≤ 2^(K+1)`, the germ
`G = logGerm P d K` has length `germDegree d K + 1`, canonical coefficients, approximates `P'/P`
within `2^-k` at the canonical points of `|z| ≤ L/E`, and is capped by `1 + 2·M·D` there. -/
theorem log_deriv_germ (P d K L E M D k : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] lower (centre P) one D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K))) :
    Γ ⊢[PRAAx] (length (logGerm P d K) ≐ succ (germDegree d K)) ⋏
      canonicalCoefficients (logGerm P d K) (germDegree d K) (succ (germDegree d K)) ⋏
      germApproximation (logGerm P d K) P L E k ⋏
      diskCap (logGerm P d K) L E (one+M*(two*D)) one :=
  .andI (germ_length _ _ _ _) (.andI (germ_coefficients _ _ _ _)
    (.andI (germ_approximation P d K L E M D k hP hd hL hD hE cap margin room prec)
      (germ_disk_cap P d K L E M D k hP hd hL hD hE cap margin room prec)))

/-- `log_deriv_germ` with a margin `|P(w)| ≥ 1/D` on a disk `|w| ≤ R/S` in place of the margin at
the centre. -/
theorem log_deriv_germ_of_margin (P d K L E M D k R S : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le two E) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (margin : Γ ⊢[PRAAx] diskMargin P R S D) (room : Γ ⊢[PRAAx] le (num 16*(M*D)) E)
    (prec : Γ ⊢[PRAAx] le (M*(two*D)*unit k) (unit (succ K))) :
    Γ ⊢[PRAAx] (length (logGerm P d K) ≐ succ (germDegree d K)) ⋏
      canonicalCoefficients (logGerm P d K) (germDegree d K) (succ (germDegree d K)) ⋏
      germApproximation (logGerm P d K) P L E k ⋏
      diskCap (logGerm P d K) L E (one+M*(two*D)) one :=
  log_deriv_germ P d K L E M D k hP hd hL hD hE cap (centre_margin P R S D hS margin) room prec

#print axioms log_deriv_germ
#print axioms log_deriv_germ_of_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermDisk
