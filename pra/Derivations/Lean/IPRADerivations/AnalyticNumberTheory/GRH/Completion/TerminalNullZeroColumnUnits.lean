import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumnTable
import IPRADerivations.Algebra.FiniteSeries.NegativePowerRoutes
import IPRADerivations.Foundations.SequenceEvaluation

/-! # The zero edge on the actual reduced residues

Both input arrays are computed from the increasing unit list.
The negative-power permutation acts by negation at exponent
zero even when the base prime divides the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry map_at)
open ModularArithmetic (negativePower negativeInverse negative_product negative_action subst_negativePower)
open PowerResidue (gcd_one_left)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight off_le zeroAllowance)
open ReducedResidues (labels label subst_labels unitAction subst_unitAction unit_action_label
  forwardTable inverseTable forward_at)
open TerminalGainSelectedCount (members)
open TerminalNullChoice (minus_of_members)
open TerminalNullChoice.Stage (table level baseShift columnOffset boxOffset
  subst_table subst_level subst_baseShift subst_columnOffset subst_boxOffset)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask subst_selected)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def residueOrderBody : PTm 2 := classOneMask (fstT (var 1)) (var 0)*sndT (var 1)

def residueWeightBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  placeWeight (TerminalOriginalPrimeGain.selected (fstT a) (var 0)) (sndT a) (fstT b) (sndT b)

def residueOrders (D q x b : PTm k) :=
  sequence (applyEntry residueOrderBody) (phi D) (pairT (labels D) (pairT q (x*b)))

def residueWeights (D places x N b : PTm k) :=
  sequence (applyEntry residueWeightBody) (phi D) (pairT (labels D) (pairT (pairT places x) (pairT N b)))

ipra_subst [residueOrders,residueWeights] [subst_sequence,subst_labels,phi]

private theorem residue_order_at (q x b τ : PTm k) :
    Γ ⊢[PRAAx] inst2 residueOrderBody τ (pairT q (x*b)) ≐ classOneMask q τ*(x*b) := by
  ipra_eval [residueOrderBody,subst_classOneMask]

private theorem residue_weight_at (places x N b τ : PTm k) :
    Γ ⊢[PRAAx] inst2 residueWeightBody τ (pairT (pairT places x) (pairT N b)) ≐
      placeWeight (TerminalOriginalPrimeGain.selected places τ) x N b := by
  ipra_eval [residueWeightBody,subst_selected,subst_placeWeight]

theorem actual_weights (D q places x N b : PTm k) :
    Γ ⊢[PRAAx] weightRows (residueOrders D q x b) (residueWeights D places x N b) (labels D) q places x N b (phi D) := by
  ipra_enter [hi] using [residueOrders,residueWeights,subst_sequence,subst_labels,phi]
  exact .andI ((map_at residueOrderBody _ _ _ _ hi).eqTrans (residue_order_at _ _ _ _))
    ((map_at residueWeightBody _ _ _ _ hi).eqTrans (residue_weight_at _ _ _ _ _))

/-- At exponent zero the action is the same as for base one. -/
theorem unit_zero_step (D p e i : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] e ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    let t := entry (unitAction D (negativePower p D e)) i
    Γ ⊢[PRAAx] lt t (phi D) ⋏ dvd D (label D i + label D t) := by
  intro t
  have power := (congrAp2 powF he (.eqRefl p)).eqTrans (pw_zero p)
  have same : Γ ⊢[PRAAx] negativePower p D e ≐ negativePower one D zero :=
    rem_of_eq (congrMul (.eqRefl _) (power.eqTrans (pw_zero one).eqSymm))
  have inv := (rem_of_eq (M := D) (congrMul same (.eqRefl (negativeInverse one D zero)))).eqTrans
    (negative_product one D zero hD (gcd_one_left D))
  have act := unit_action_label _ _ _ _ hD inv hi
  have eq := (congrMul (.eqRefl (label D i)) power).eqTrans (Common.mul_one_right _)
  exact .andI act.andE₁ (dvd_congr (congrAdd eq act.andE₂.eqSymm)
    (negative_action p D e (label D i) hD))

theorem unit_zero_rows {A W q places x N b m h g D E r a : PTm k} (p M j : PTm k)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hD : Γ ⊢[PRAAx] le one D) (div : Γ ⊢[PRAAx] dvd q D)
    (ha : Γ ⊢[PRAAx] lt a r) (he : Γ ⊢[PRAAx] entry E a ≐ zero)
    (reads : Γ ⊢[PRAAx] weightRows A W (labels D) q places x N b (phi D)) :
    Γ ⊢[PRAAx] zeroRows M (table A W m h j g (phi D)) (entry (forwardTable p D E r) a)
      (level m h j) (phi D) (labels D) q places x N b m (columnOffset m h j g) (boxOffset m h j g) := by
  ipra_rw [forward_at p D E r a ha] using [subst_zeroRows]
  ipra_enter [hi] with [hm,hh,room,hD,div,he,reads] using [subst_labels,subst_weightRows,
    subst_unitAction,subst_negativePower,subst_entry,subst_level,subst_table,subst_baseShift,
    subst_columnOffset,subst_boxOffset,phi,dvd,rem]
  have link := unit_zero_step _ (Syn.shift p) _ _ hD he hi
  exact .andI (dvd_trans_all div link.andE₂)
    (.andI (site_caps_of_table (j := Syn.shift j) (Syn.shift M) hm hh room reads hi)
      (site_caps_of_table (j := Syn.shift j) (Syn.shift M) hm hh room reads link.andE₁))

theorem actual_zero_column {q places x N m h g D E r a : PTm k} (p J M j b : PTm k)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hD : Γ ⊢[PRAAx] le one D) (div : Γ ⊢[PRAAx] dvd q D)
    (ha : Γ ⊢[PRAAx] lt a r) (he : Γ ⊢[PRAAx] entry E a ≐ zero)
    (hx : Γ ⊢[PRAAx] le one x) (hn : Γ ⊢[PRAAx] le x N) (rows : Γ ⊢[PRAAx] members q D places) :
    let Q := phi D
    let K := table (residueOrders D q x b) (residueWeights D places x N b) m h j g Q
    let R := forwardTable p D E r
    let n := level m h j
    let Z := zeroSum M K (entry R a) n Q
    Γ ⊢[PRAAx] inst2 (pB directedMatrix) a
        (pairT Q (siteData p J M K R (inverseTable p D E r) E n r)) ≐ pw p J*Z ⋏
      le Z (Q*zeroAllowance x N b m (columnOffset m h j g) (boxOffset m h j g)) := by
  intro Q K R n Z
  have caps := unit_zero_rows p M j hm hh room hD div ha he (actual_weights D q places x N b)
  exact .andI (zero_column _ _ _ _ _ _ _ _ _ _ _ he)
    (zero_sum_le (off_le b hx hn) hq (minus_of_members rows) caps)

#print axioms actual_weights
#print axioms unit_zero_step
#print axioms actual_zero_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
