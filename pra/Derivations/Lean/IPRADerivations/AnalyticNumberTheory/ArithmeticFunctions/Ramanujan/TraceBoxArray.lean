import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMixedColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitTransport
import IPRADerivations.Foundations.SignedActionBlocks

/-! # Congruence of the mixed trace test on a rectangular array

Each slot uses only its two input rows modulo K. At K = P D these
split tests reassemble into the mixed test on the full array. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (splitReal splitImag split_mod subst_rank)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (rowMajor_iff liftZ liftQ)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTests (f g : ZB) (L T P K x : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    mixedAt f g (pred (Syn.shift P)) (Syn.shift T) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftQ η).re (liftQ η).im)

theorem mixed_slots (f g : ZB) (L T P D x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le one (mixedBit f g L T P D x η))
      (rowTests f g L T P (P*D) x η) := by
  unfold rowTests
  have b := rowMajor_iff (splitReal f g) (splitImag f g) mixedRow (-ZT.ofNat T)
    (ZT.ofNat one) η _ L (phi P) (mixedData T P (P*D) x) (Common.one_le_mul _ _ hp hd)
  refine b.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_))
  simp only [Syn.shift,subst_mixedData,PTm.subst_mul,phi,subst_ap2,liftZ,ZT.subst_neg,
    ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
  exact mixed_row f g _ _ _ (Syn.shift x) (var 0) (liftQ η) (Order.shift_one_le hp)

theorem rowTests_mod (f g r s : ZB) (L T P K x y : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.blockMod f r L (phi P) x y K)
    (hi : Γ ⊢[PRAAx] ZB.blockMod g s L (phi P) x y K) :
    Γ ⊢[PRAAx] Fm.iff (rowTests f g L T P K x η) (rowTests r s L T P K y η) := by
  ipra_rw [← rank_phi P hp] at hr using [ZB.subst_blockMod]
  ipra_rw [← rank_phi P hp] at hi using [ZB.subst_blockMod]
  unfold rowTests
  refine .iffAll ?_
  unfold ZB.blockMod ZB.matrixMod at hr hi
  have a := hr.allImpOpen
  have b := hi.allImpOpen
  simp only [Syn.shift,subst_rank,PTm.subst_pred] at a b
  have h := Prf.impI (split_mod f g r s _ (Syn.shift T) _ _ _ (liftQ η)
    (Order.shift_one_le hk).wk a b)
  exact .iffI
    (.impI (.impI ((h.wk.wk.impE Prf.hyp0).iffMp (Prf.hyp1.impE Prf.hyp0))))
    (.impI (.impI ((h.wk.wk.impE Prf.hyp0).iffMpr (Prf.hyp1.impE Prf.hyp0))))

theorem mixedBit_mod (f g r s : ZB) (L T P D x y : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] ZB.blockMod f r L (phi P) x y (P*D))
    (hi : Γ ⊢[PRAAx] ZB.blockMod g s L (phi P) x y (P*D)) :
    Γ ⊢[PRAAx] Fm.iff (le one (mixedBit f g L T P D x η))
      (le one (mixedBit r s L T P D y η)) :=
  (mixed_slots f g L T P D x η hp hd).iffTrans
    ((rowTests_mod f g r s L T P _ x y η hp (Common.one_le_mul _ _ hp hd) hr hi).iffTrans
      (mixed_slots r s L T P D y η hp hd).iffSymm)

#print axioms rowTests_mod
#print axioms mixed_slots
#print axioms mixedBit_mod

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
