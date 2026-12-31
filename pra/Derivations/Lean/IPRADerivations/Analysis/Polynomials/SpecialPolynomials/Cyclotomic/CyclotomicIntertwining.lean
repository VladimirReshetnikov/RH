import IPRADerivations.Algebra.QuadraticIntertwiningEquality
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicIntertwining
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicScalar

/-! # Cyclotomic powers commute with a change of frame

The input for a single basis vector is the regular matrix obtained
from the corresponding coordinate column. Thus the two frames,
the input and their composite all respect scalar multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm linear_unit selectRow unitArgs slices sliceArgs agrees agreesRow
    intertwines_mul intertwines_of_agrees mulArgs)
open CyclotomicPowerMatrix (powerMatrix)
open CyclotomicTraceDerivative (integral_basis)
open GaussianPolynomialMultiplicationMatrix (slot)
open QuadraticMonicBlocks (regular regularArgs regular_intertwines)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_respects (A : QBody) (a b : ZT n) (P U V l x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] respects (regular A) a b P U V l (regularArgs (cyclotomicRow P) (phi P) V x) :=
  regular_intertwines powerMatrix A a b (cyclotomicRow P) (stdCol (phi P) (slot (phi P) l))
    (phi P) U V (pairT l P) x (integral_basis _ hp) (power_encoding P l hp hl)

theorem target_respects (A : QBody) (a b : ZT n) (P U V l x p : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] respects (target A) a b P U U l (pairT p (frameArgs P U V x)) := by
  refine intertwines_of_agrees _ _ _ _ _ _ _ _ _ _ _ _
    (regular_respects A a b P U U l (pairT p x) hp hl) ?_
  unfold agrees agreesRow
  ipra_enter [_hi,_hj] using [regularArgs,frameArgs,subst_cyclotomicRow,subst_pairT,phi]
  exact qt_symm (target_read _ _ _ _ _ _ _ _)

theorem basis_regular (a b : ZT n) (P U V x p t s r : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hr : Γ ⊢[PRAAx] lt r (V*phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((inputMatrix selectRow.transpose).cell s r (inputArgs P V one (unitArgs t)))
      (basisInput.cell s r (pairT p (pairT t (frameArgs P U V x)))) :=
  qt_trans (qt_symm (input_cell selectRow.transpose a b P U V x p s r one (unitArgs t) hp hs hr))
    (linear_unit basisInput a b _ _ _ _ _ _ ht)

theorem basis_respects (a b : ZT n) (P U V l x p t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P)) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P)) :
    Γ ⊢[PRAAx] respects basisInput a b P U V l (pairT p (pairT t (frameArgs P U V x))) := by
  refine intertwines_of_agrees _ _ _ _ _ _ _ _ _ _ _ _
    (regular_respects (slices selectRow.transpose) a b P U V l (sliceArgs (phi P) one (unitArgs t)) hp hl) ?_
  unfold agrees agreesRow
  ipra_enter [hs,hr] with [hp,ht] using [regularArgs,frameArgs,sliceArgs,unitArgs,subst_cyclotomicRow,
    subst_pairT,phi]
  exact basis_regular (ZT.ofNat zero) (ZT.ofNat zero) _ _ _ _ _ _ _ _ hp ht hs hr

def full (A B : QBody) := (target A).mul (basisInput.mul (target B))

def fullArgs (T P U V x p t : PTm n) :=
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  let z := frameArgs P U V x
  mulArgs a b (U*phi P) (pairT p z)
    (mulArgs a b (V*phi P) (pairT p (pairT t z)) (pairT p (frameArgs P V U x)))

theorem full_respects (A B : QBody) (T P U V l x p t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P)) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P)) :
    Γ ⊢[PRAAx] respects (full A B) (-ZT.ofNat T) (ZT.ofNat one) P U V l (fullArgs T P U V x p t) := by
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  have r := target_respects B a b P V U l x p hp hl
  have w := basis_respects a b P U V l x p t hp hl ht
  have u := target_respects A a b P U V l x p hp hl
  exact intertwines_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u
    (intertwines_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w r)

#print axioms regular_respects
#print axioms target_respects
#print axioms basis_regular
#print axioms basis_respects
#print axioms full_respects

end LeanProofs.IPRA.Analysis.CyclotomicFrame
