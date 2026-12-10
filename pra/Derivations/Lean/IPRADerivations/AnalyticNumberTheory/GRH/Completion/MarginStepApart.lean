import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivScheduled
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountContradiction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes

/-!
# A margin of a table keeps the roots of its split away

A root `r` of the split of a table `S` is an approximate zero of `S`, and `S` is Lipschitz on a
disk where it is capped; so a root close to a point `x` forces `S(x)` to be small. Read backwards:
a margin of `S` at `x` puts every root of the split at a distance from `x` that depends on the
margin, the cap and the error of the split only, not on the degree of the table or the number of
roots.

* `budgeted_root_residual`: if the split of `S` pays its coefficient error on the disk of radius
  `ρ + 1` (`errorNumerator S bound (ρ+1)·2^p ≤ errorDenominator S bound t`, the hypothesis of
  `SplitLogDerivScheduled.budgeted_log_derivative`), then `|S(R_i)| ≤ 1/2^p` for every listed root
  with `|R_i| ≤ ρ + 1`. (`RetainedTaylorSplitValueError.listed_root_residual` is the nonprincipal
  scheduled instance; this form covers the principal split as well.)
* `small_near_root` (a root forces a small value): with the cap `|S(x + w)| ≤ M` on `|w| ≤ 1/Dc`,
  canonical `x`, `r`, `|x − r| ≤ e/F`, `2·Dc·e ≤ F` and `|S(r)| ≤ 1/U`:

      `|S(x)| ≤ 8·Dc·M·e/F + 1/U`           (as `(8·Dc·M·e·U + F)/(U·F)`).

* `point_apart`: the contrapositive at one point: `|S(x)| ≥ m/D` with
  `(8·Dc·M·e·U + F)·D < m·U·F` gives `|x − r| ≥ e/F`, where the smallness of `S(r)` is only needed
  under the hypothesis `|x − r| ≤ e/F`.
* `apart_of_margin`: for the root list `R` of a split that pays its error, `|x| ≤ ρ`:
  `TubeMarksNodes.factorsApart R x e F` from the margin `|S(x)| ≥ m/D`, the cap and
  `(8·Dc·M·e·2^p + F)·D < m·2^p·F`.
* `nonprincipal_apart`, `principal_apart`: the scheduled splits
  (`NonprincipalExponentTaylorSplit`, `PrincipalTaylorSplit`), `ρ = anchor J`, `p = k + 1`.

In the form `e/F ≈ (margin − E)/slope`: `e/F < (m/D − 1/2^p)/(8·Dc·M)`.

Not proved here (explicit hypotheses): the success tag of the split, the cap of the table about
`x`, the margin at `x`, the position `|x| ≤ ρ`, `x` canonical, `2·Dc·e ≤ F` and the strict
inequality between the margin and the forced bound. No margin is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (qsub bounded distanceBounded squaredTolerance qnormSq)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  norm_from_distance_same)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at qmul_congr
  qmul_zero_right)
open GaussianTaylorSplitCore (returnedRoots returned_roots_canonical root_count
  returned_product_evaluation)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator error_denominator_positive
  buffer_error)
open GeneratedExponentTables (block count)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open PrimeWindowNearOneVariation (difference_from_circle)
open ChartDictionaryAffine (centreCap subst_centreCap)
open ContourCountContradiction (lower_bounded_absurd)
open TubeMarksNodes (factorsApart)
open MarginStepTaylor (circle_of_centre_cap)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst errorNumerator [subst_ap2, GaussianPositiveRealArithmetic.numerator,
  RationalSupMetric.numeratorOf, ZT.subst]
ipra_subst errorDenominator [subst_ap2]

/-! ### Roots of a split are approximate zeros of the table -/

/-- **The residual at a listed root** of a split that pays its coefficient error:
`|S(R_i)| ≤ 1/2^p` if `|R_i| ≤ ρ + 1`. -/
theorem budgeted_root_residual (S bound t ρ p i : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hi : Γ ⊢[PRAAx] lt i (length (returnedRoots S bound t)))
    (hz : Γ ⊢[PRAAx] bounded (entry (returnedRoots S bound t) i) (succ ρ) one) :
    Γ ⊢[PRAAx] bounded (evaluate S (entry (returnedRoots S bound t) i)) one (unit p) := by
  let R := returnedRoots S bound t
  let z := entry R i
  have hidx := lt_congr (.eqRefl _) (root_count S bound t hs) hi
  have e := (returned_product_evaluation S bound t z hs).eqTrans
    ((qmul_congr (.eqRefl _)
      (GaussianReconstructionRoots.product_listed_zero R _ i hidx)).eqTrans (qmul_zero_right _))
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive p)).iffMp
    (distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ (error_denominator_positive S bound t) (unit_positive p)
        budget (buffer_error S bound t z (succ ρ) hS hs (Common.one_le_succ ρ) hz)))

/-! ### A root forces a small value -/

/-- **A root forces a small value.** `|S(x)| ≤ 8·Dc·M·e/F + 1/U` if `|x − r| ≤ e/F`,
`|S(r)| ≤ 1/U`, and `|S(x + w)| ≤ M` on `|w| ≤ 1/Dc` with `2·Dc·e ≤ F`. -/
theorem small_near_root (S d x r Dc M U e F : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ d) (hx : Γ ⊢[PRAAx] canonical x)
    (hr : Γ ⊢[PRAAx] canonical r) (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F)
    (hU : Γ ⊢[PRAAx] le one U) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (near : Γ ⊢[PRAAx] bounded (qsub x r) e F)
    (resid : Γ ⊢[PRAAx] bounded (evaluate S r) one U) :
    Γ ⊢[PRAAx] bounded (evaluate S x) (num 8*(Dc*M)*e*U+F) (U*F) := by
  have hUF : Γ ⊢[PRAAx] le one (U*F) := Common.one_le_mul _ _ hU hF
  have lip : Γ ⊢[PRAAx] distanceBounded (evaluate S r) (evaluate S x) (num 8*(Dc*M)*e) F :=
    difference_from_circle S d x r Dc e F M hS hx hr hDc hF (distance_symmetric x r e F hF near)
      hhalf (circle_of_centre_cap S d x Dc M hS hDc cap)
  have lip' : Γ ⊢[PRAAx] distanceBounded (evaluate S x) (evaluate S r) (num 8*(Dc*M)*e*U) (U*F) :=
    distance_radius_mono _ _ _ F _ (U*F) hF hUF (le_of_eq_add (d := zero) (by ipra_ring))
      (distance_symmetric _ _ _ F hF lip)
  have res' : Γ ⊢[PRAAx] bounded (evaluate S r) F (U*F) :=
    bounded_radius_mono _ one U F (U*F) hU hUF (le_of_eq_add (d := zero) (by ipra_ring)) resid
  exact norm_from_distance_same hUF lip' res'

/-- **A margin keeps a root away.** `|S(x)| ≥ m/D` with `(8·Dc·M·e·U + F)·D < m·U·F` gives
`|x − r| ≥ e/F`; the residual `|S(r)| ≤ 1/U` is needed only if `|x − r| ≤ e/F`. -/
theorem point_apart (S d x r Dc M U m D e F : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ d) (hx : Γ ⊢[PRAAx] canonical x)
    (hr : Γ ⊢[PRAAx] canonical r) (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F)
    (hU : Γ ⊢[PRAAx] le one U) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*e*U+F)*D) (m*(U*F)))
    (resid : Γ ⊢[PRAAx] bounded (qsub x r) e F ⟶ bounded (evaluate S r) one U) :
    Γ ⊢[PRAAx] lower (qsub x r) e F := by
  refine .orE (RationalArgmin.total (squaredTolerance e F) (qnormSq (qsub x r))) Prf.hyp0 ?_
  have near : (bounded (qsub x r) e F :: Γ) ⊢[PRAAx] bounded (qsub x r) e F := Prf.hyp0
  exact lower_bounded_absurd (evaluate S x) m D _ (U*F) _ hD.wk
    (Common.one_le_mul _ _ hU hF).wk low.wk
    (small_near_root S d x r Dc M U e F hS.wk hx.wk hr.wk hDc.wk hF.wk hU.wk hhalf.wk cap.wk near
      (resid.wk.impE near)) gap.wk

/-- A point within `e/F ≤ 1` of `x`, `|x| ≤ ρ`, lies in the disk of radius `ρ + 1`. -/
theorem root_in_disk (x r ρ e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (heF : Γ ⊢[PRAAx] le e F) (hxρ : Γ ⊢[PRAAx] bounded x ρ one)
    (near : Γ ⊢[PRAAx] bounded (qsub x r) e F) : Γ ⊢[PRAAx] bounded r (succ ρ) one :=
  bounded_radius_mono r (e+ρ*F) F (succ ρ) one hF (le_refl one) (by ipra_le sl heF)
    (norm_from_distance_same hF (distance_symmetric x r e F hF near)
      (bounded_radius_mono x ρ one (ρ*F) F (le_refl one) hF
        (le_of_eq_add (d := zero) (by ipra_ring)) hxρ))

/-! ### The root list of a split -/

/-- **The roots of the split are away from a point with a margin.** -/
theorem apart_of_margin (S bound t x ρ p Dc M m D e F : PTm n)
    (hS : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x ρ one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : Γ ⊢[PRAAx] centreCap S x one Dc M one)
    (low : Γ ⊢[PRAAx] lower (evaluate S x) m D)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*e*unit p+F)*D) (m*(unit p*F))) :
    Γ ⊢[PRAAx] factorsApart (returnedRoots S bound t) x e F := by
  have canon := returned_roots_canonical S bound t hs
  have heF : Γ ⊢[PRAAx] le e F :=
    le_trans (le_trans (le_congr (one_mul e) (.eqRefl _) (Common.mul_le_mul hDc (le_refl e)))
      (le_of_eq_add (d := Dc*e) (by ipra_ring))) hhalf
  unfold factorsApart
  ipra_enter [hi] with [hS, hs, budget, hx, hxρ, hDc, hF, hD, hhalf, cap, low, gap, canon, heF]
    using [subst_length, subst_entry, subst_unit, subst_centreCap]
  refine point_apart _ _ _ _ _ _ (unit _) _ _ _ _ hS hx
    (canonical_coefficient_at _ (var 0) canon hi) hDc hF (unit_positive _) hD hhalf cap low gap
    (.impI ?_)
  exact budgeted_root_residual _ _ _ _ _ (var 0) hS.wk hs.wk budget.wk hi.wk
    (root_in_disk _ _ _ _ _ hF.wk heF.wk hxρ.wk Prf.hyp0)

/-- **The nonprincipal scheduled split.** For the character with ordinal `b` modulo `q` at level
`J`: the roots `NonprincipalExponentTaylorSplit.roots` of the split of the table of stage `k + 1`
are at distance at least `e/F` from a point `x`, `|x| ≤ anchor J`, where the table has the margin
`m/D`, if `(8·Dc·M·e·2^(k+1) + F)·D < m·2^(k+1)·F`. -/
theorem nonprincipal_apart (q b J k x Dc M m D e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : let T := entry (block q) b
      Γ ⊢[PRAAx] centreCap (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k))
        x one Dc M one)
    (low : let T := entry (block q) b
      Γ ⊢[PRAAx] lower
        (evaluate (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)) x) m D)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*e*unit (succ k)+F)*D) (m*(unit (succ k)*F))) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] factorsApart (NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k)
      x e F := by
  intro T
  let S := NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)
  exact apart_of_margin S (horizon q J (succ k)) (splitStage q J k) x (anchor J) (succ k) Dc M m D
    e F (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _)
    ((GaussianTaylorSplitCore.returned_status S (horizon q J (succ k))
      (splitStage q J k)).eqSymm.eqTrans hs)
    (RetainedTaylorSplitValueError.scheduled_budget q b J k hq hb hs) hx hxρ hDc hF hD hhalf cap
    low gap

/-- **The principal scheduled split.** The roots `PrincipalTaylorSplit.roots q J k` of the split
of `PrincipalTaylorSplit.source q J (k+1)` are at distance at least `e/F` from a point `x`,
`|x| ≤ anchor J`, where the table has the margin `m/D`, if
`(8·Dc·M·e·2^(k+1) + F)·D < m·2^(k+1)·F`. -/
theorem principal_apart (q J k x Dc M m D e F : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : Γ ⊢[PRAAx] centreCap (PrincipalTaylorSplit.source q J (succ k)) x one Dc M one)
    (low : Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ k)) x) m D)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*e*unit (succ k)+F)*D) (m*(unit (succ k)*F))) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J k) x e F :=
  apart_of_margin (PrincipalTaylorSplit.source q J (succ k)) (horizon q J (succ k))
    (splitStage q J k) x (anchor J) (succ k) Dc M m D e F
    (PrincipalTaylorSplit.source_length _ _ _)
    ((GaussianTaylorSplitCore.returned_status (PrincipalTaylorSplit.source q J (succ k))
      (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans hs)
    (PrincipalTaylorSplitValueError.split_budget q J k hs) hx hxρ hDc hF hD hhalf cap low gap

#print axioms budgeted_root_residual
#print axioms small_near_root
#print axioms apart_of_margin
#print axioms nonprincipal_apart
#print axioms principal_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepApart
