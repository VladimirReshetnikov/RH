import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotBox
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Rounded unit phases with a proved bound `|c_i| ≤ 1`

The pole test of the continuation (`FinitePolePilotBox.phaseBounds`, the hypothesis `hc` of
`OffAxisTop` and `OffAxisTest`) takes phases `c_i` with `|c_i| ≤ 1`. The phases stand for
`e^{iτ a_i}` with the Taylor arguments `a_i`; a finite Taylor sum of the exponential at `iτ a_i`
lies only near the unit circle, possibly outside the unit disk. This module rounds an arbitrary
raw value into the unit disk, by a program, and proves the bound without hypothesis.

* `select b x y = b·x + (1 ∸ b)·y` (`select_one`, `select_zero`);
* `unitPhase q`: `q` if the bounded checker `GaussianRationalMetric.check q 1 1` accepts `|q| ≤ 1`,
  else `0`; `unit_phase_bounded`: `|unitPhase q| ≤ 1` for every `q`; `unit_phase_eq`: it is `q`
  when `|q| ≤ 1`;
* `roundedPhase q k = unitPhase (q · 2^k/(2^k+1))`; `rounded_phase_bounded`: `|·| ≤ 1` for every
  `q`, `k`; `rounded_phase_close`: if `|q| ≤ 1 + 2^-k` (which holds when `q` is within `2^-k` of a
  point of the unit circle) then `|roundedPhase q k - q| ≤ 2^-k`;
* `expPhase argument τ K k`: the program of the node `i` and the datum `x` that rounds the Taylor
  sum `∑_{j ≤ K} (i τ a_i)^j / j!` (`GaussianRationalPolynomialExponential.scalarSum`) at precision
  `k`, with `a_i = argument(i,x)`, `τ = τ(i,x)`, `K = K(i,x)`, `k = k(i,x)`;
  `exp_phase_bounds`: `phaseBounds (expPhase argument τ K k) M x` for every `M`, `x`, with no
  hypothesis: this discharges `hc` for these phases. `exp_phase_close`: the rounded phase is within
  `2^-k` of the Taylor sum when the Taylor sum has norm at most `1 + 2^-k`.

Not proved here: that the Taylor sum `∑_{j ≤ K} (iτa)^j/j!` is within `2^-k` of the unit circle
(i.e. `|E_K(iτa)| ≤ 1 + 2^-k`) for `K` large compared with `|τ a|` and `k`; it is the hypothesis of
`exp_phase_close` only, not of `exp_phase_bounds`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryPhases

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical qadd qmul qzero ofGaussian positive_product subst_qmul subst_qzero
  subst_ofGaussian)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub check checker_boolean checker_reflection)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalPolynomialExponential (scalarSum subst_scalarSum)
open FinitePolePilotBox (phaseBounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Selection -/

/-- `b·x + (1 ∸ b)·y`. -/
def select (b x y : PTm n) : PTm n := b*x + monus one b*y
ipra_subst select

theorem select_one {b : PTm n} (x y : PTm n) (h : Γ ⊢[PRAAx] b ≐ one) : Γ ⊢[PRAAx] select b x y ≐ x := by
  unfold select
  have m : Γ ⊢[PRAAx] monus one b ≐ zero := (congrMonus (.eqRefl one) h).eqTrans (monus_self one)
  exact (congrAdd (congrMul h (.eqRefl x)) (congrMul m (.eqRefl y))).eqTrans (by ipra_ring)

theorem select_zero {b : PTm n} (x y : PTm n) (h : Γ ⊢[PRAAx] b ≐ zero) : Γ ⊢[PRAAx] select b x y ≐ y := by
  unfold select
  have m : Γ ⊢[PRAAx] monus one b ≐ one := (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)
  exact (congrAdd (congrMul h (.eqRefl x)) (congrMul m (.eqRefl y))).eqTrans (by ipra_ring)

/-! ### Projection to the unit disk -/

/-- `q` if `|q| ≤ 1`, else `0`. -/
def unitPhase (q : PTm n) : PTm n := select (check q one one) q qzero
ipra_subst unitPhase [subst_select,GaussianRationalMetric.check,subst_qzero]

theorem zero_bounded : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one := by
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  have e : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero := by
    ipra_gauss_eq with [h1] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]
  exact bound_congr e (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono_one (zero_le one) (radius_bounded zero one (le_refl one)))

/-- `|unitPhase q| ≤ 1` for every `q`. -/
theorem unit_phase_bounded (q : PTm n) : Γ ⊢[PRAAx] bounded (unitPhase q) one one := by
  refine .orE (checker_boolean q one one) ?_ ?_
  · exact bound_congr (select_zero q qzero Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) zero_bounded
  · exact bound_congr (select_one q qzero Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      ((checker_reflection q one one).iffMp Prf.hyp0)

/-- On the unit disk the projection is the identity. -/
theorem unit_phase_eq (q : PTm n) (h : Γ ⊢[PRAAx] bounded q one one) : Γ ⊢[PRAAx] unitPhase q ≐ q :=
  select_one q qzero ((checker_reflection q one one).iffMpr h)

/-! ### Rounding at a precision -/

/-- The factor `2^k/(2^k+1)`. -/
def shrink (k : PTm n) : PTm n := radiusPoint (unit k) (succ (unit k))
ipra_subst shrink [subst_radiusPoint,subst_unit]

/-- The rounded phase `unitPhase (q · 2^k/(2^k+1))`. -/
def roundedPhase (q k : PTm n) : PTm n := unitPhase (qmul (shrink k) q)
ipra_subst roundedPhase [subst_unitPhase,subst_qmul,subst_shrink]

theorem rounded_phase_bounded (q k : PTm n) : Γ ⊢[PRAAx] bounded (roundedPhase q k) one one :=
  unit_phase_bounded _

private theorem succ_positive (U : PTm n) : Γ ⊢[PRAAx] le one (succ U) :=
  le_of_eq_add (d := U) (by ipra_ring)

/-- If `|q| ≤ 1 + 2^-k`, the shrunk value is in the unit disk. -/
theorem shrunk_bounded (q k : PTm n) (h : Γ ⊢[PRAAx] bounded q (succ (unit k)) (unit k)) :
    Γ ⊢[PRAAx] bounded (qmul (shrink k) q) one one := by
  let U := unit k
  have hU : Γ ⊢[PRAAx] le one U := unit_positive k
  have prod := bounded_product (shrink k) q U (succ U) (succ U) U (succ_positive U) hU
    (radius_bounded U (succ U) (succ_positive U)) h
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (succ_positive U) hU) (le_refl one)
    (le_of_eq_add (d := zero) (by ipra_ring)) prod

theorem rounded_phase_scaled (q k : PTm n) (h : Γ ⊢[PRAAx] bounded q (succ (unit k)) (unit k)) :
    Γ ⊢[PRAAx] roundedPhase q k ≐ qmul (shrink k) q :=
  unit_phase_eq _ (shrunk_bounded q k h)

/-- `q · 2^k/(2^k+1) - q = -(1/(2^k+1)) · q`. -/
theorem shrink_defect (q k : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (shrink k) q) q ≐ qmul (qnegative (radiusPoint one (succ (unit k)))) q := by
  have hU : Γ ⊢[PRAAx] le one (unit k) := unit_positive k
  have hS : Γ ⊢[PRAAx] le one (succ (unit k)) := succ_positive _
  ipra_gauss_eq with [hU, hS] using [shrink, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- **Rounding error.** If `|q| ≤ 1 + 2^-k` then `|roundedPhase q k - q| ≤ 2^-k`. -/
theorem rounded_phase_close (q k : PTm n) (h : Γ ⊢[PRAAx] bounded q (succ (unit k)) (unit k)) :
    Γ ⊢[PRAAx] distanceBounded (roundedPhase q k) q one (unit k) := by
  let U := unit k
  have hU : Γ ⊢[PRAAx] le one U := unit_positive k
  have hS : Γ ⊢[PRAAx] le one (succ U) := succ_positive U
  have small : Γ ⊢[PRAAx] bounded (qnegative (radiusPoint one (succ U))) one (succ U) :=
    bounded_negative _ _ _ hS (radius_bounded one (succ U) hS)
  have prod := bounded_product _ q one (succ U) (succ U) U hS hU small h
  have defect : Γ ⊢[PRAAx] bounded (qsub (qmul (shrink k) q) q) one U :=
    bound_congr (shrink_defect q k).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (positive_product _ _ hS hU) hU
        (le_of_eq_add (d := zero) (by ipra_ring)) prod)
  have hq : Γ ⊢[PRAAx] qsub (roundedPhase q k) q ≐ qsub (qmul (shrink k) q) q :=
    GaussianRationalSyntheticDivision.qsub_congr (rounded_phase_scaled q k h) (.eqRefl q)
  exact bound_congr hq.eqSymm (.eqRefl _) (.eqRefl _) defect

/-! ### The phases of the pole test -/

/-- The imaginary unit. -/
def imagUnit : PTm n := ofGaussian (ComplexLogarithmRemainder.code (ZT.ofNat zero) (ZT.ofNat one)) one

/-- The Taylor sum `∑_{j ≤ K} (i τ a)^j / j!`. -/
def taylorPhase (a τ K : PTm n) : PTm n := scalarSum (qmul (qmul imagUnit τ) a) K

/-- The phase program of the node `i = var 0` and the datum `x = var 1`: the Taylor sum of
`e^{i τ a_i}` of order `K`, rounded at precision `k`, with `a_i = argument(i,x)` and the programs
`τ`, `K`, `k` read at `(i,x)`. -/
def expPhase (argument τ K k : PTm 2) : PTm 2 := roundedPhase (taylorPhase argument τ K) k

theorem exp_phase_at (argument τ K k : PTm 2) (i x : PTm n) :
    inst2 (expPhase argument τ K k) i x =
      roundedPhase (taylorPhase (inst2 argument i x) (inst2 τ i x) (inst2 K i x)) (inst2 k i x) := by
  simp [expPhase,taylorPhase,imagUnit,inst2,subst_roundedPhase,subst_scalarSum,subst_qmul,subst_ofGaussian]

/-- **The phase bound of the pole test**, with no hypothesis. -/
theorem exp_phase_bounds (argument τ K k : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] phaseBounds (expPhase argument τ K k) M x := by
  refine .allI (.impI ?_)
  rw [exp_phase_at]
  exact rounded_phase_bounded _ _

/-- The rounded phase of a node is within `2^-k` of its Taylor sum, if the Taylor sum has norm at
most `1 + 2^-k`. -/
theorem exp_phase_close (argument τ K k : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] bounded (taylorPhase (inst2 argument i x) (inst2 τ i x) (inst2 K i x))
      (succ (unit (inst2 k i x))) (unit (inst2 k i x))) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (expPhase argument τ K k) i x)
      (taylorPhase (inst2 argument i x) (inst2 τ i x) (inst2 K i x)) one (unit (inst2 k i x)) := by
  rw [exp_phase_at]
  exact rounded_phase_close _ _ h

#print axioms unit_phase_bounded
#print axioms rounded_phase_close
#print axioms exp_phase_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryPhases
