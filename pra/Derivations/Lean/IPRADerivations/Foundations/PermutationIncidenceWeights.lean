import IPRADerivations.Foundations.PermutationIncidenceBalance
import IPRADerivations.Foundations.NaturalGram

/-! # Weighted sums with a constant weight on the active labels

A function vanishing at the absent label ignores every weight outside
the support. Two tables of equal total mass thus give the same signed
sum for weights of the form H − (Wᵢ + G), even if W varies off support. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Foundations.PermutationIncidence

open_ipra
open MasterCertificate (entry subst_entry)
open SequenceEvaluation (applyEntry apply_entry_at)
open NaturalGram (dot subst_dot terms_at)
open Neighbors (active subst_active)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantAt (z v w : PTm n) := active z * v ≐ active z * w
ipra_subst constantAt [subst_active]

def mass (f : PTm 2) (x M Q : PTm n) := ap2 (sumF (applyEntry f)) Q (pairT M x)
ipra_subst mass

def offsetWeight : PTm 2 := entry (fstT (var 1)) (var 0) + sndT (var 1)

def weighted (f : PTm 2) (x M W Q G : PTm n) :=
  dot (applyEntry f) offsetWeight Q (pairT M x) (pairT W G)
ipra_subst weighted [subst_dot]

theorem offset_weight_at (W G s : PTm n) :
    Γ ⊢[PRAAx] inst2 offsetWeight s (pairT W G) ≐ entry W s + G := by
  ipra_eval [offsetWeight,subst_entry]

private theorem scale_at {f : PTm 2} {x z v w : PTm n} (G : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (h : Γ ⊢[PRAAx] constantAt z v w) :
    Γ ⊢[PRAAx] inst2 f z x * (v+G) ≐ (w+G) * inst2 f z x := by
  ipra_rcases eq_or_ne z zero as off | onSite with [hz,h]
  · have gone := (congrInst2 f off (.eqRefl _)).eqTrans hz
    exact (mul_eq_zero_of_left gone).eqTrans (mul_eq_zero_of_right gone).eqSymm
  · have e := Common.eqb_compl_one_of_ne onSite
    have same := ((congrMul e (.eqRefl v)).eqTrans (one_mul _)).eqSymm.eqTrans
      (h.eqTrans ((congrMul e (.eqRefl w)).eqTrans (one_mul _)))
    exact (mul_comm _ _).eqTrans (congrMul (congrAdd same (.eqRefl _)) (.eqRefl _))

theorem weighted_constant {f : PTm 2} {x M W Q w : PTm n} (G : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero)
    (flat : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      constantAt (entry (Syn.shift M) (var 0)) (entry (Syn.shift W) (var 0)) (Syn.shift w))) :
    Γ ⊢[PRAAx] weighted f x M W Q G ≐ (w+G) * mass f x M Q := by
  unfold weighted dot mass
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [hs] with [hz] using [subst_inst2]
  ipra_rw [terms_at,offset_weight_at,apply_entry_at]
  exact scale_at _ hz (flat.allOpen.wk.impE hs)

theorem balanced_shift {f : PTm 2} {x M U W Q : PTm n} (H G w : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero)
    (same : Γ ⊢[PRAAx] mass f x U Q ≐ mass f x M Q)
    (flat : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      (constantAt (entry (Syn.shift M) (var 0)) (entry (Syn.shift W) (var 0)) (Syn.shift w) ⋏
       constantAt (entry (Syn.shift U) (var 0)) (entry (Syn.shift W) (var 0)) (Syn.shift w)))) :
    Γ ⊢[PRAAx] H * mass f x U Q + weighted f x M W Q G ≐
      H * mass f x M Q + weighted f x U W Q G := by
  refine congrAdd (congrMul (.eqRefl _) same)
    ((weighted_constant (w := w) G hz ?_).eqTrans
      ((congrMul (.eqRefl _) same.eqSymm).eqTrans (weighted_constant (w := w) G hz ?_).eqSymm))
  · ipra_enter [hs]
    exact (flat.allOpen.wk.impE hs).andE₁
  · ipra_enter [hs]
    exact (flat.allOpen.wk.impE hs).andE₂

#print axioms offset_weight_at
#print axioms weighted_constant
#print axioms balanced_shift

end LeanProofs.IPRA.Foundations.PermutationIncidence
