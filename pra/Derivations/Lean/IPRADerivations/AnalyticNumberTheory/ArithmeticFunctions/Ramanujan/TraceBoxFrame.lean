import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxArray
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxClearing

/-! # The support condition on a rational array

Apply the conductor conditions to the quotients. The separate level
test on the full numerator certifies that these divisions are exact
and that the quotients vanish at the principal level. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (rowMajor_iff liftZ liftQ split_all fraction_column integralBit dividesColumn)
open LeanProofs.IPRA.ZB (rowMajor quotientRow)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientConditions (f g : ZB) (L T P H l x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    localConditions (quotientRow f) (quotientRow g) (Syn.shift T) (Syn.shift P) (Syn.shift l)
      (pairT (Syn.shift H) (pairT (var 0) (Syn.shift x))))

theorem cleared_iff (f g : ZB) (L T P H D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (le one (mixedBit f g L T P (H*D) x η))
      (quotientConditions f g L T P H l x ⋏ le one (levelBit f g L T P (H*D) x η)) := by
  have h := Common.one_le_mul _ _ hh hd
  have d := rowMajor_iff f g originalRow (-ZT.ofNat T) (ZT.ofNat one) η _ L (phi P) x h
  refine (mixed_slots f g L T P _ x η hp h).iffTrans
    (Prf.iffTrans ?_ (.iffAnd (.iffRefl _) d.iffSymm))
  unfold quotientConditions
  refine Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)) (split_all _ _ _)
  have a : Γ.map Fm.shift ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat (Syn.shift T))
      (ZT.ofNat one) (liftQ η)) (ZT.ofNat (Syn.shift D)) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  have t : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift P) (pw (Syn.shift T) (Syn.shift l)) := by
    simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift
  simp only [Syn.shift,PTm.subst_mul,phi,subst_ap2,liftZ,ZT.subst_neg,
    ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero,originalRow,inst2,subst_pairT,Syn.subst_var]
  exact cleared_slot f g _ _ _ _ _ _ (liftQ η)
    (Order.shift_one_le hp) (Order.shift_one_le hh) (Order.shift_one_le hd) a (Gcd.shift_coprime hc) t

def levelCondition (f g : ZB) (L T P H D x : PTm n) (η : QT n) :=
  let N := L*phi P
  let w := pairT (phi P) x
  let F := rowMajor f originalRow
  let G := rowMajor g originalRow
  le one (integralBit F G H N w) ⋏
    dividesColumn (quotientRow F) (quotientRow G) (-ZT.ofNat T) (ZT.ofNat one) η D N (pairT H w)

theorem level_condition (f g : ZB) (L T P H D x : PTm n) (η : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] Fm.iff (le one (levelBit f g L T P (H*D) x η))
      (levelCondition f g L T P H D x η) :=
  fraction_column _ _ _ _ _ _ _ _ _ hd hh hn

#print axioms cleared_iff
#print axioms level_condition

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
