import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Probability.UnionUtility

/-! # The least radius containing a finite signed array

Maximize the absolute difference of each pair of natural entries.
The maximizing index witnesses that a nonzero array meets the
boundary of its box. The empty array has radius zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Common (ad)
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero ne_zero_of_one_le)
open LeanProofs.IPRA.Probability.ExpectationCorollaries (adB inst2_adB ad_zero)
open LeanProofs.IPRA.Probability.UnionUtility (mxF agF mx_upper ag_attains)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (f : ZB) (N p : PTm n) := ap2 (mxF (adB f.pos f.neg)) N p
def radiusIndex (f : ZB) (N p : PTm n) := ap2 (agF (adB f.pos f.neg)) N p

ipra_subst radius [subst_ap2]
ipra_subst radiusIndex [subst_ap2]

theorem radius_le (f : ZB) (N p i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (ad (f.val i p).pos (f.val i p).neg) (radius f N p) := by
  have h := mx_upper (adB f.pos f.neg) (x := p) hi
  rw [inst2_adB] at h
  exact h

theorem radius_spec (f : ZB) (N p : PTm n) (h : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (radiusIndex f N p) N ⋏
      (ad (f.val (radiusIndex f N p) p).pos (f.val (radiusIndex f N p) p).neg ≐ radius f N p) := by
  have form := Common.pos_of_one_le h
  have ai := congrAp2 (agF (adB f.pos f.neg)) form (.eqRefl p)
  have mx := congrAp2 (mxF (adB f.pos f.neg)) form (.eqRefl p)
  have top := ag_attains (Γ := Γ) (adB f.pos f.neg) (pred N) p
  have eq := (congrInst2 (adB f.pos f.neg) ai (.eqRefl p)).eqTrans (top.andE₂.eqTrans mx.eqSymm)
  rw [inst2_adB] at eq
  exact .andI (lt_congr ai.eqSymm form.eqSymm top.andE₁) eq

theorem radius_positive (f : ZB) (N p i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hn : Γ ⊢[PRAAx] LeanProofs.IPRA.neg (ZT.eq (f.val i p) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] le one (radius f N p) := by
  refine le_trans (one_le_of_ne_zero (.impI ?_)) (radius_le f N p i hi)
  ipra_branch h
  exact hn.wk.impE ((add_zero _).eqTrans ((ad_zero h).eqTrans (zero_add _).eqSymm))

theorem radius_nonempty (f : ZB) (N p : PTm n) (hr : Γ ⊢[PRAAx] le one (radius f N p)) :
    Γ ⊢[PRAAx] le one N := by
  refine one_le_of_ne_zero (.impI ?_)
  ipra_branch h
  exact (ne_zero_of_one_le hr.wk).impE
    ((congrAp2 (mxF (adB f.pos f.neg)) h (.eqRefl p)).eqTrans
      (Probability.UnionUtility.mx_zero _ _))

theorem radius_nonzero (f : ZB) (N p : PTm n) (hr : Γ ⊢[PRAAx] le one (radius f N p)) :
    Γ ⊢[PRAAx] lt (radiusIndex f N p) N ⋏
      LeanProofs.IPRA.neg (ZT.eq (f.val (radiusIndex f N p) p) (ZT.ofNat zero)) := by
  have top := radius_spec f N p (radius_nonempty f N p hr)
  refine .andI top.andE₁ (.impI ?_)
  ipra_branch h
  exact (ne_zero_of_one_le hr.wk).impE (top.andE₂.wk.eqSymm.eqTrans
    ((IntOrder.zabs_congr (ZT.toZ_eq h)).eqTrans (IntOrder.zabs_ofNat zero)))

#print axioms radius_le
#print axioms radius_spec
#print axioms radius_positive
#print axioms radius_nonempty
#print axioms radius_nonzero

end LeanProofs.IPRA.ZB
