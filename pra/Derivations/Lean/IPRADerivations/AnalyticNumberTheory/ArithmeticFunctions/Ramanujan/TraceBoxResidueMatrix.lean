import IPRADerivations.Algebra.QuadraticResiduePacking
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedDigit

/-! # Reading two frame matrices from bounded residue codes

Each frame has one code for all primes. The last two fields of the
translated frame carry the codes, and the reader chooses the word
to decode from these fields. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open Totient (phi)
open LeanProofs.IPRA.QBody (residueMatrix residueArgs subst_residueArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def readerBody (word : PTm 2) : QT 11 :=
  residueMatrix.cell (var 1) (var 0)
    (residueArgs (var 8) (phi (var 3)) (inst2 word (var 9) (var 10)))

def residueReader (word : PTm 2) := QBody.bundle (readerBody word)

theorem residue_reader (word : PTm 2) (T P U V a K b c p s h : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      ((residueReader word).cell s h (pairT p (translatedFrame T P U V a K (pairT b c))))
      (residueMatrix.cell s h (residueArgs K (phi P) (inst2 word b c))) := by
  have e := QBody.bundle_at (Γ := Γ) (readerBody word) h ![s,p,P,U,V,T,a,K,b,c]
  simp only [readerBody,QBody.cell,QBody.val,ZB.subst_val,subst_pairT,
    subst_residueArgs,phi,subst_ap2,subst_inst2] at e
  exact e

def residueLeft := residueReader (var 0)
def residueRight := residueReader (var 1)

theorem residue_left (T P U V a K b c p s h : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (residueLeft.cell s h (pairT p (translatedFrame T P U V a K (pairT b c))))
      (residueMatrix.cell s h (residueArgs K (phi P) b)) :=
  residue_reader (var 0) T P U V a K b c p s h

theorem residue_right (T P U V a K b c p s h : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (residueRight.cell s h (pairT p (translatedFrame T P U V a K (pairT b c))))
      (residueMatrix.cell s h (residueArgs K (phi P) c)) :=
  residue_reader (var 1) T P U V a K b c p s h

#print axioms residue_reader
#print axioms residue_left
#print axioms residue_right

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
