import IPRADerivations.Algebra.QuadraticRowMajor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelRows

/-! # One principal test on the entire array of trace coordinates

Concatenate all transformed slots. Testing this column at modulus P D
is equivalent to the original lattice condition in each slot together
with a single level test on the concatenation of the input slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative (splitReal splitImag)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (principalBit rowMajor_iff split_all liftZ liftQ)
open LeanProofs.IPRA.ZB (rowMajor)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixedRe (f g : ZB) := rowMajor (splitReal f g) mixedRow
def mixedIm (f g : ZB) := rowMajor (splitImag f g) mixedRow
def arrayArgs (T P D x : PTm n) := pairT (phi P) (mixedData T P (P*D) x)

def mixedBit (f g : ZB) (L T P D x : PTm n) (η : QT n) :=
  principalBit (mixedRe f g) (mixedIm f g) (-ZT.ofNat T) (ZT.ofNat one) η
    (P*D) (L*phi P) (arrayArgs T P D x)

def originalRow : PTm 2 := pairT (var 0) (var 1)

def levelBit (f g : ZB) (L T P D x : PTm n) (η : QT n) :=
  principalBit (rowMajor f originalRow) (rowMajor g originalRow) (-ZT.ofNat T) (ZT.ofNat one) η
    D (L*phi P) (pairT (phi P) x)

theorem mixed_iff (f g : ZB) (L T P D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (le one (mixedBit f g L T P D x η))
      (differentLattice f g L T P l x ⋏ le one (levelBit f g L T P D x η)) := by
  have b := rowMajor_iff (splitReal f g) (splitImag f g) mixedRow (-ZT.ofNat T)
    (ZT.ofNat one) η _ L (phi P) (mixedData T P (P*D) x) (Common.one_le_mul _ _ hp hd)
  have d := rowMajor_iff f g originalRow (-ZT.ofNat T) (ZT.ofNat one) η _ L (phi P) x hd
  refine b.iffTrans (Prf.iffTrans ?_ (.iffAnd (.iffRefl _) d.iffSymm))
  unfold differentLattice
  refine Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)) (split_all _ _ _)
  have h : Γ.map Fm.shift ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat (Syn.shift T))
      (ZT.ofNat one) (liftQ η)) (ZT.ofNat (Syn.shift D)) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  have t : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift P) (pw (Syn.shift T) (Syn.shift l)) := by
    simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift
  simp only [Syn.shift,subst_mixedData,PTm.subst_mul,phi,subst_ap2,liftZ,ZT.subst_neg,
    ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero,originalRow,inst2,subst_pairT,Syn.subst_var]
  exact row_criterion f g _ _ _ _ (Syn.shift x) (var 0) (liftQ η)
    (Order.shift_one_le hp) (Order.shift_one_le hd) h (Gcd.shift_coprime hc) t

#print axioms mixed_iff

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
