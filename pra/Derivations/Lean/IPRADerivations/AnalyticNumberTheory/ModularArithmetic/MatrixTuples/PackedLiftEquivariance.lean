import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugateLifts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftLinks

/-! # Passing from exact local conjugacy to every pair of units

For a selected frame, equivariance on rational lifts gives the
equivariance required at the finite signature depth. Both input
residues, and therefore both invertibility tests, stay unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 31400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F : PTm 2}
  {p a m h z b V d y E X Y L K s v W T j : PTm n}

theorem linksLifts.atCodes (l : Γ ⊢[PRAAx] linksLifts A p a m h z b V d y E)
    (ix : Γ ⊢[PRAAx] integralRect p L m m) (iy : Γ ⊢[PRAAx] integralRect p K m m)
    (bx : let q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X))
    (by' : let q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] basisChange q m Y (frameInverse q m m Y))
    (dx : Γ ⊢[PRAAx] localPack p (signatureDepth a m h) m m L ≐ X)
    (dy : Γ ⊢[PRAAx] localPack p (signatureDepth a m h) m m K ≐ Y)
    (eq : Γ ⊢[PRAAx] matEq L (pieceScaled p a m z K) m m) :
    Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E (inst2 A X y) (inst2 A Y y) := by
  dsimp only at bx by'
  ipra_rw [← dx] at bx using [subst_basisChange,subst_frameInverse]
  ipra_rw [← dy] at by' using [subst_basisChange,subst_frameInverse]
  ipra_rw [← dx,← dy] using [subst_linksFixed,subst_inst2]
  exact linksLifts.atPair l ix iy bx by' eq

theorem linksLifts.units (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (l : Γ ⊢[PRAAx] linksLifts A p a m h z b V d y E) :
    Γ ⊢[PRAAx] linksUnits A p a m h z b V d y E := by
  unfold linksUnits unitLinkRow
  ipra_enter [bx,by',eq] with [hp,c,l] using [Fermat.subst_prime,subst_pieceClass,subst_linksLifts,
    subst_basisChange,subst_frameInverse,subst_signatureDepth,subst_ap2,subst_pieceSource,
    subst_pieceTarget,subst_keyMatrix,subst_linksFixed,subst_inst2]
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  ipra_obtain ⟨ix,iy,dx,dy,conj⟩ := frameKeys_realize hp f bx.andE₁ by'.andE₁ eq
  exact linksLifts.atCodes l ix iy bx by' dx dy conj

#print axioms linksLifts.atCodes
#print axioms linksLifts.units

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
