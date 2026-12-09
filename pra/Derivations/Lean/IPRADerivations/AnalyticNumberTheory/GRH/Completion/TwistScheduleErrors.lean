import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostRow

/-!
# The schedule inequalities of the twisted Mellin identity

`MellinTwistPrincipal.mellin_against_twisted_named` keeps, besides the point, quadrature and
matching hypotheses, the schedule inequalities

* `htw : twistPhaseClock d s' ≤ headPrecision r b`, `hrel : relativeColumnPrecision q s' ≤ headPrecision r b`,
* `hXm : momentCutoff r₀ b 0 ≤ headCutoff r b`, `hlm : momentClock r₀ b 0 ≤ headPrecision r b`,

and its errors contain `twistBridgeError` (over `2^p`) and `twistClassError` (over `2^{s'}·2^r`).
This module chooses the twist column precision as a program and discharges these inequalities
from lower bounds on `r` that do not involve `r` (`X = headCutoff r b`, `s = nameClock r b`,
`p = headPrecision r b`):

* `twistColumnLevel q r b m = binaryLength X + (s + columnBits q b m)` with
  `columnBits q b m = binaryLength (cutoffSlope b·signedConst q b) + (m + 3)`,
  `signedConst q b = b⁴·3·(count q + 1)·(twistCost + 2)`.
* `twist_clock_split`: `twistPhaseClock d s = 2s + twistPhaseClock d 0` (the clock is affine with
  slope two); `relative_split`: `relativeColumnPrecision q s = relativeColumnPrecision q 0 + s`.
* `twist_phase_fits`, `relative_column_fits`: `htw` and `hrel` at `s' = twistColumnLevel q r b m`
  for `r ≥ 2·columnBits q b m + twistPhaseClock d 0` and `r ≥ relativeColumnPrecision q 0`
  (`TwistScheduleCutoff.precision_room`: `p ≥ 2(s+1) + 2·binaryLength X + r`).
* `twist_class_small`: `twistClassError q b X r s'·2^{m+2} ≤ 2^{s'}·2^r` for
  `r ≥ binaryLength (b⁴·columnError q) + m + 3`: the signed part
  `b⁴·signedError q X·2^{m+3} = X·binaryLength X·signedConst q b·2^{m+3}` is paid by
  `2^{s'} = 2^{binaryLength X}·2^s·2^{columnBits}`, since `binaryLength X ≤ (s+1)·cutoffSlope b ≤
  2^s·cutoffSlope b` (`TwistScheduleCutoff.cutoff_bits`).
* `twist_bridge_small`: `twistBridgeError q a b j H T·2^{m+2} ≤ 2^p` once
  `p ≥ binaryLength (twistBridgeCap q b T) + m + 2` (`MellinCostRow.cost_sum_bound`).
* `principal_cutoff`, `principal_clock`: `hXm` and `hlm` for `r ≥ binaryLength (momentCutoff r₀ b 0)`
  and `r ≥ momentClock r₀ b 0` (the moment cutoff is at most `2^{t} ≤ 2^{t·2b}`,
  `t = binaryLength (momentCutoff r₀ b 0)`, and `MellinCostSchedule.head_cutoff_large`).
* `principal_small`: `b⁴·2^m ≤ 2^{r₀}` for `r₀ ≥ binaryLength b⁴ + m`.

Not proved here: nothing is open; each statement is derived from its listed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleErrors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinCostRow (rowBound cost_sum_bound)
open MellinCostSchedule (pays head_precision_later head_cutoff_large)
open MellinTwistClassSum (signedError columnError)
open MellinTwistQuadrature (twistBridgeError twistClassError)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrincipalRightVaryingMomentName (momentCutoff momentClock)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open StageOneOverlapClassSum (headCutoff headPrecision nameClock)
open TwistScheduleCutoff (cutoffSlope cutoff_bits precision_room name_clock_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The twist column precision -/

/-- The constant of the signed error: `b⁴·3·(count q + 1)·(twistCost + 2)`. -/
def signedConst (q b : PTm n) : PTm n := (b*b*(b*b))*(num 3*(succ (count q)*(twistCost+two)))

/-- The bits of the twist column precision beyond `binaryLength X + s`. -/
def columnBits (q b m : PTm n) : PTm n := binaryLength (cutoffSlope b*signedConst q b)+succ (m+two)

/-- The twist column precision `s' = binaryLength X + (nameClock r b + columnBits q b m)`. -/
def twistColumnLevel (q r b m : PTm n) : PTm n :=
  binaryLength (headCutoff r b)+(nameClock r b+columnBits q b m)

theorem twist_clock_split (d s : PTm n) : Γ ⊢[PRAAx] twistPhaseClock d s ≐ two*s+twistPhaseClock d zero := by
  unfold twistPhaseClock CharacterHalfTurnReadback.halfTurnClock CharacterRootPhaseCutoffs.phasePrecisionFloor
  ipra_ring

theorem relative_split (q s : PTm n) :
    Γ ⊢[PRAAx] relativeColumnPrecision q s ≐ relativeColumnPrecision q zero+s := by
  unfold relativeColumnPrecision
  ipra_ring

/-- **The twist phase clock fits under the head precision.** -/
theorem twist_phase_fits (q d r b m : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (htw : Γ ⊢[PRAAx] le (two*columnBits q b m+twistPhaseClock d zero) r) :
    Γ ⊢[PRAAx] le (twistPhaseClock d (twistColumnLevel q r b m)) (headPrecision r b) := by
  have room := precision_room r b hb
  have h : Γ ⊢[PRAAx] le (two*(binaryLength (headCutoff r b)+(nameClock r b+columnBits q b m))+
      twistPhaseClock d zero) (headPrecision r b) := by
    ipra_le! with [room, htw]
  exact le_congr (twist_clock_split d _).eqSymm (.eqRefl _) h

/-- **The relative column precision fits under the head precision.** -/
theorem relative_column_fits (q d r b m : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (htw : Γ ⊢[PRAAx] le (two*columnBits q b m+twistPhaseClock d zero) r)
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q zero) r) :
    Γ ⊢[PRAAx] le (relativeColumnPrecision q (twistColumnLevel q r b m)) (headPrecision r b) := by
  have room := precision_room r b hb
  have hrs := name_clock_later (Γ := Γ) r b
  have h : Γ ⊢[PRAAx] le (relativeColumnPrecision q zero+
      (binaryLength (headCutoff r b)+(nameClock r b+columnBits q b m))) (headPrecision r b) := by
    ipra_le! with [room, htw, hrel, hrs]
  exact le_congr (relative_split q _).eqSymm (.eqRefl _) h

/-! ### The class error -/

/-- **Twisted class error.** At `s' = twistColumnLevel q r b m`,
`twistClassError q b X r s'·2^{m+2} ≤ 2^{s'}·2^r`. -/
theorem twist_class_small (q b r m : PTm n)
    (hr : Γ ⊢[PRAAx] le (binaryLength ((b*b*(b*b))*columnError q)+succ (m+two)) r) :
    Γ ⊢[PRAAx] le (twistClassError q b (headCutoff r b) r (twistColumnLevel q r b m)*unit (m+two))
      (unit (twistColumnLevel q r b m)*unit r) := by
  let X := headCutoff r b
  let s := nameClock r b
  let B := binaryLength X
  let c := columnBits q b m
  let Q := cutoffSlope b
  let G := signedConst q b
  let s' := twistColumnLevel q r b m
  let U := unit (m+two)
  let V := unit (succ (m+two))
  have hV : Γ ⊢[PRAAx] V ≐ U*two := pw_succ two (m+two)
  have bits : Γ ⊢[PRAAx] le B (unit s*Q) :=
    le_trans (cutoff_bits r b) (mul_le_mul_right Q (RationalClosure.succ_le_two_pow s))
  have hX : Γ ⊢[PRAAx] le X (unit B) := (binary_length_correct X).andE₁
  have pc : Γ ⊢[PRAAx] le ((Q*G)*V) (unit c) := pays (Q*G) (succ (m+two))
  -- the signed part
  have s1 : Γ ⊢[PRAAx] le ((X*B)*(G*V)) ((unit B*(unit s*Q))*(G*V)) :=
    mul_le_mul_right _ (Common.mul_le_mul hX bits)
  have s2 : Γ ⊢[PRAAx] le ((unit B*unit s)*((Q*G)*V)) ((unit B*unit s)*unit c) := mul_le_mul_left _ pc
  have eS : Γ ⊢[PRAAx] (unit B*unit s)*unit c ≐ unit s' :=
    (congrMul (pw_add two B s).eqSymm (.eqRefl _)).eqTrans
      ((pw_add two (B+s) c).eqSymm.eqTrans (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] B+s+c ≐ B+(s+c)) (.eqRefl _)))
  have e1 : Γ ⊢[PRAAx] (headCutoff r b*binaryLength (headCutoff r b))*(signedConst q b*unit (succ (m+two))) ≐
      ((b*b*(b*b))*signedError q (headCutoff r b))*unit (succ (m+two)) := by
    unfold signedError signedConst
    ipra_ring
  have e2 : Γ ⊢[PRAAx] (unit B*(unit s*Q))*(G*V) ≐ (unit B*unit s)*((Q*G)*V) := by ipra_ring
  have part1 : Γ ⊢[PRAAx] le (((b*b*(b*b))*signedError q X)*V) (unit s') :=
    le_congr e1 eS (le_trans (le_congr (.eqRefl _) e2 s1) s2)
  -- the column part
  have part2 : Γ ⊢[PRAAx] le (((b*b*(b*b))*columnError q)*V) (unit r) := le_trans (pays _ _) (unit_monotone hr)
  have part1' : Γ ⊢[PRAAx] le (((b*b*(b*b))*signedError q X)*(U*two)) (unit s') :=
    le_congr (congrMul (.eqRefl _) hV) (.eqRefl _) part1
  have part2' : Γ ⊢[PRAAx] le (((b*b*(b*b))*columnError q)*(U*two)) (unit r) :=
    le_congr (congrMul (.eqRefl _) hV) (.eqRefl _) part2
  have total := add_le_add₂ (mul_le_mul_right (unit r) part1') (mul_le_mul_right (unit s') part2')
  have eL : Γ ⊢[PRAAx] two*(twistClassError q b X r s'*U) ≐
      ((b*b*(b*b))*signedError q X)*(U*two)*unit r+((b*b*(b*b))*columnError q)*(U*two)*unit s' := by
    unfold twistClassError
    ipra_ring
  have eR : Γ ⊢[PRAAx] unit s'*unit r+unit r*unit s' ≐ two*(unit s'*unit r) := by ipra_ring
  exact Common.mul_cancel_le Common.one_le_two (le_congr eL.eqSymm eR total)

/-! ### The bridge error -/

/-- A bound of the numerator of the twisted bridge error at the cutoff `T`. -/
def twistBridgeCap (q b T : PTm n) : PTm n :=
  T*((binaryLength T*(succ (count q)*two))*((b*b*(b*b))*(T*rowBound T+two)))

/-- **Twisted bridge error.** `twistBridgeError·2^{m+2} ≤ 2^p` once
`p ≥ binaryLength (twistBridgeCap q b T) + m + 2`. -/
theorem twist_bridge_small (q a b j H T m p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hp : Γ ⊢[PRAAx] le (binaryLength (twistBridgeCap q b T)+(m+two)) p) :
    Γ ⊢[PRAAx] le (twistBridgeError q a b j H T*unit (m+two)) (unit p) := by
  have c := cost_sum_bound T a b j (b*H) b hb hb h3
  have e : Γ ⊢[PRAAx] le (twistBridgeError q a b j H T) (twistBridgeCap q b T) :=
    mul_le_mul_left T (mul_le_mul_left _ (mul_le_mul_left _ (add_le_add_right two c)))
  exact le_trans (mul_le_mul_right _ e) (le_trans (pays _ _) (unit_monotone hp))

/-! ### The principal schedule -/

/-- **Moment cutoff under the head cutoff.** -/
theorem principal_cutoff (r r₀ b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (binaryLength (momentCutoff r₀ b zero)) r) :
    Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (headCutoff r b) := by
  let t := binaryLength (momentCutoff r₀ b zero)
  have hR : Γ ⊢[PRAAx] le one (stride one b) := positive_product _ _ (Common.one_le_succ one) hb
  have ht : Γ ⊢[PRAAx] le (unit t) (cutoff (stride one b) t) :=
    unit_monotone (le_congr (Common.mul_one_right t) (.eqRefl _) (mul_le_mul_left t hR))
  exact le_trans (binary_length_correct _).andE₁ (le_trans ht (head_cutoff_large r b t hb h))

/-- **Moment clock under the head precision.** -/
theorem principal_clock (r r₀ b : PTm n) (h : Γ ⊢[PRAAx] le (momentClock r₀ b zero) r) :
    Γ ⊢[PRAAx] le (momentClock r₀ b zero) (headPrecision r b) :=
  le_trans h (head_precision_later r b)

/-- **Principal error.** `b⁴·2^m ≤ 2^{r₀}` once `r₀ ≥ binaryLength b⁴ + m`. -/
theorem principal_small (b m r₀ : PTm n) (h : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+m) r₀) :
    Γ ⊢[PRAAx] le ((b*b*(b*b))*unit m) (unit r₀) :=
  le_trans (pays _ _) (unit_monotone h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleErrors
