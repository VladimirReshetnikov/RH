import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPolynomialFibre
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFibreInverse

/-! # A single conjugation and its inverse preserve polynomial fibres

The auxiliary matrix on the moved side is recomputed by evaluating
the original polynomial. Its equality with the conjugated auxiliary
matrix transports the strong plane. Thus the deterministic frame
search has the same result on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 25600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixHorner
open RationalMatrixValuation
open RationalRadicalConjugacy (embed)
open RationalSlicedFrame (movedAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m b r K L B C D U W T d y R S Q : PTm n}

def polynomialChoice (F : PTm 2) (p a m d y K : PTm n) :=
  shearChoice p a (a+one) (scalarHorner F K m d y (succ d)) m

ipra_subst polynomialChoice [subst_shearChoice,subst_scalarHorner]

theorem polynomialFibre.choice (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y K)
    (h' : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y L)
    (ok : Γ ⊢[PRAAx] lt (polynomialChoice F p a m d y K) (shearCandidateSize p a (a+one) m)) :
    Γ ⊢[PRAAx] polynomialChoice F p a m d y K ≐ polynomialChoice F p a m d y L :=
  shearChoice_eq hp (scalarHorner_integral F _ hp h.andE₂.andE₁ hf)
    (scalarHorner_integral F _ hp h'.andE₂.andE₁ hf) h.andE₁ h'.andE₁ ok

theorem polynomialFibre.conjugate (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul S Q m m m) (identityMat m) m m)
    (qs : Γ ⊢[PRAAx] matEq (matMul Q S m m m) (identityMat m) m m)
    (h : let A := scalarHorner F K m d y (succ d)
      Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T
        (matMul (matMul S A m m m) Q m m m) (matMul (matMul S K m m m) Q m m m)) :
    Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y (matMul (matMul S K m m m) Q m m m) := by
  have e := scalarHorner_conjugate F K y (le_refl (succ d)) sq qs
  exact shearFibre.congr hp h h.andE₂.andE₁ (eqAt hp (matEq_symm e)) (eqAt hp (matEq_refl _ _ _))

theorem polynomialFibre.forward (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y K)
    (counts : Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    let M := fibreMove p a m b r B U W T R
    let Y := embed B U (rationalLift p b r R) m b r
    Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y (movedAction K M m) ⋏
      modAt p one (movedAction K M m) (matMul K (RationalRadicalConjugacy.shear Y m) m m m) m m := by
  have inv := shearFibre.inverse R h
  have next := shearFibre.forward hp h counts hr
  exact .andI (polynomialFibre.conjugate hp inv.andE₂ inv.andE₁ next.andE₁) next.andE₂

theorem polynomialFibre.backward (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y K)
    (counts : Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    let M := fibreMove p a m b r B U W T R
    let Y := embed B U (rationalLift p b r R) m b r
    let L := matMul (matMul (complement M m) K m m m) (RationalRadicalConjugacy.shear M m) m m m
    Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y L ⋏
      modAt p one L (matMul K (complement Y m) m m m) m m := by
  have inv := shearFibre.inverse R h
  have next := shearFibre.backward hp h counts hr
  exact .andI (polynomialFibre.conjugate hp inv.andE₁ inv.andE₂ next.andE₁) next.andE₂

#print axioms polynomialFibre.choice
#print axioms polynomialFibre.conjugate
#print axioms polynomialFibre.forward
#print axioms polynomialFibre.backward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
