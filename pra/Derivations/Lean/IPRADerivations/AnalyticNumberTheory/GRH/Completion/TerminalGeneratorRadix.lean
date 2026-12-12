import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! Encode a tuple of generators by Horner evaluation at 1 + 2 R Q.
A first differing coordinate with gap 1/Q gives the same gap after
every remaining Horner step, provided each coordinate has norm ≤ R.
Equal earlier coordinates use the same observation codes. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRadix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (horner horner_succ horner_congr_entries qadd qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (qsub bounded bounded_of_cleared distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radix (R Q : PTm n) := one+(R+R)*Q

def code (X k R Q : PTm n) := horner X (naturalPoint (radix R Q)) k

def cap (X k R : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  bounded (entry (Syn.shift X) (var 0)) (Syn.shift R) one)

def first (X Y t Q : PTm n) :=
  (Fm.all (lt (var 0) (Syn.shift t) ⟶ entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))) ⋏
    lower (qsub (entry X t) (entry Y t)) one Q

def apart (X Y k R Q : PTm n) :=
  lower (qsub (code X k R Q) (code Y k R Q)) one Q

ipra_subst radix
ipra_subst code
ipra_subst cap [Syn.subst_shift,Syn.shift_subst]
ipra_subst first [Syn.subst_shift,Syn.shift_subst]
ipra_subst apart

theorem point (L : PTm n) :
    Γ ⊢[PRAAx] lower (naturalPoint L) L one ⋏ bounded (naturalPoint L) L one := by
  have e : Γ ⊢[PRAAx] one*one*normSq (scale L oneCode) ≐ L*L*(one*one) :=
    (congrMul (.eqRefl _) ((normSq_scale L oneCode).eqTrans (congrMul (.eqRefl _) normSq_one))).eqTrans
      (by ipra_ring)
  exact .andI (lower_from_representation _ _ _ _ _ (le_refl one) (le_refl one)
    (natural_point_represents L) (le_congr e (.eqRefl _) (le_refl _)))
    (bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one)
      (natural_point_represents L) (le_congr (.eqRefl _) e (le_refl _)))

theorem advance (x y a b R Q : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] lower (qsub x y) one Q)
    (ha : Γ ⊢[PRAAx] bounded a R one) (hb : Γ ⊢[PRAAx] bounded b R one) :
    Γ ⊢[PRAAx] lower (qsub (qadd (qmul x (naturalPoint (radix R Q))) a)
      (qadd (qmul y (naturalPoint (radix R Q))) b)) one Q := by
  let z := naturalPoint (radix R Q)
  have lo := product_lower _ _ _ _ _ _ hQ (le_refl one) h (point (radix R Q)).andE₁
  have diff : Γ ⊢[PRAAx] distanceBounded (qmul (qsub x y) z)
      (qsub (qadd (qmul x z) a) (qadd (qmul y z) b)) (R+R) one :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (bounded_difference_one hb ha)
  refine lower_after_error (qmul (qsub x y) z) _ one ((R+R)*Q) Q
    (positive_product _ _ (le_trans hR (le_add_right R R)) hQ) hQ
    (lower_congr (.eqRefl _) (one_mul _) (Common.mul_one_right Q) lo) ?_
  exact distance_radius_mono _ _ _ _ _ _ (le_refl one) hQ (by ipra_le 0) diff

private theorem start (X Y t R Q : PTm n) (h : Γ ⊢[PRAAx] first X Y t Q) :
    Γ ⊢[PRAAx] apart X Y (succ t) R Q := by
  have p := horner_congr_entries X Y (naturalPoint (radix R Q)) t t h.andE₁ (le_refl _)
  refine lower_congr ?_ (.eqRefl _) (.eqRefl _) h.andE₂
  refine Prf.eqTrans ?_ (qsub_congr (horner_succ _ _ _).eqSymm (horner_succ _ _ _).eqSymm)
  ipra_gauss_eq with [p]

private theorem step (X Y j t R Q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] bounded (entry X j) R one) (hb : Γ ⊢[PRAAx] bounded (entry Y j) R one)
    (h : Γ ⊢[PRAAx] first X Y t Q) (ih : Γ ⊢[PRAAx] lt t j ⟶ apart X Y j R Q) :
    Γ ⊢[PRAAx] lt t (succ j) ⟶ apart X Y (succ j) R Q := by
  ipra_cases (lt_or_le t j) as [later,early] with [hR,hQ,ha,hb,h,ih]
  · refine .impI (Prf.wk ?_)
    exact lower_congr (qsub_congr (horner_succ _ _ _).eqSymm (horner_succ _ _ _).eqSymm)
      (.eqRefl _) (.eqRefl _) (advance _ _ _ _ _ _ hR hQ (ih.impE later) ha hb)
  · refine .impI ?_
    ipra_branch ht with [early,h]
    have eq := le_antisymm (Common.le_of_lt_succ ht) early
    ipra_rw [← eq] using [subst_apart]
    exact start _ _ _ _ _ h

theorem separated (X Y k t R Q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] cap X k R) (hy : Γ ⊢[PRAAx] cap Y k R)
    (ht : Γ ⊢[PRAAx] lt t k) (h : Γ ⊢[PRAAx] first X Y t Q) :
    Γ ⊢[PRAAx] apart X Y k R Q := by
  suffices e : Γ ⊢[PRAAx] lt t k ⟶ apart X Y k R Q from e.impE ht
  ipra_induct_upto k (by exact ⟨trivial,trivial⟩) using [subst_apart]
  · exact .impI (le_lt_absurd _ (zero_le _) Prf.hyp0)
  · ipra_step [ih,hj] with [hR,hQ,h] using [subst_first,subst_apart]
    exact step _ _ _ _ _ _ hR hQ (hx.allOpen.wk.wk.impE hj) (hy.allOpen.wk.wk.impE hj) h ih

#print axioms separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRadix
