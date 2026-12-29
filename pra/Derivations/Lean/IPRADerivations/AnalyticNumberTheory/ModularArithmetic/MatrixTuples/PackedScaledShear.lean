import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearPieceMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledResidue

/-! # Conjugation of scaled residues on a shear family

In the scaled frame the first solution of the shear equation gives an
integral change of basis. Its two codes act on every member of the
family, independently of the projector used to certify membership. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalRadicalConjugacy (embed subst_embed)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m b r A K B C D U W T X : PTm n}

def fibreEmbed (p a m b r B U W T R : PTm n) :=
  let z := firstWord p a b r W T R
  embed B U (rationalLift (pw p (a+one)) b r z) m b r

ipra_subst fibreEmbed [subst_embed,subst_rationalLift,subst_firstWord,subst_ap2]

theorem shearFibre.scaled_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K) :
    Γ ⊢[PRAAx] integralRect p (inScaledFrame p a B C D U m b r K) m m :=
  inScaledFrame_integral hp h.andE₁.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁

theorem shearFibre.scaled_unit (R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K) :
    let E := fibreEmbed p a m b r B U W T R
    Γ ⊢[PRAAx] unimodular p (RationalRadicalConjugacy.shear E m) (complement E m) m :=
  frameShear_unimodular hp h.andE₁.andE₁
    (integral_rationalLift (pw p (a+one)) b r (firstWord p a b r W T R) hp)

theorem shearFibre.scaled_forward (k R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (l : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T X
      (movedAction K (fibreMove p a m b r B U W T R) m)) :
    let M := fibreMove p a m b r B U W T R
    let E := fibreEmbed p a m b r B U W T R
    Γ ⊢[PRAAx] scaledResidue p a k B C D U m b r (movedAction K M m) ≐
      conjugate (pw p (a+k)) m (localPack p (a+k) m m (RationalRadicalConjugacy.shear E m))
        (localPack p (a+k) m m (complement E m)) (scaledResidue p a k B C D U m b r K) := by
  have g := shearFibre.scaled_unit R hp h
  let Z := rationalLift (pw p (a+one)) b r (firstWord p a b r W T R)
  exact localPack_conjugate (a+k) hp g.andE₁ g.andE₂.andE₁
    (shearFibre.scaled_integral hp h) (shearFibre.scaled_integral hp l)
    (inScaledFrame_motion a Z K hp h.andE₁.andE₁).andE₁

theorem shearFibre.scaled_backward (k R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (l : let M := fibreMove p a m b r B U W T R
      Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T X
        (matMul (matMul (complement M m) K m m m) (RationalRadicalConjugacy.shear M m) m m m)) :
    let M := fibreMove p a m b r B U W T R
    let E := fibreEmbed p a m b r B U W T R
    let L := matMul (matMul (complement M m) K m m m) (RationalRadicalConjugacy.shear M m) m m m
    Γ ⊢[PRAAx] scaledResidue p a k B C D U m b r L ≐
      conjugate (pw p (a+k)) m (localPack p (a+k) m m (complement E m))
        (localPack p (a+k) m m (RationalRadicalConjugacy.shear E m)) (scaledResidue p a k B C D U m b r K) := by
  have g := shearFibre.scaled_unit R hp h
  let Z := rationalLift (pw p (a+one)) b r (firstWord p a b r W T R)
  exact localPack_conjugate (a+k) hp g.andE₂.andE₁ g.andE₁
    (shearFibre.scaled_integral hp h) (shearFibre.scaled_integral hp l)
    (inScaledFrame_motion a Z K hp h.andE₁.andE₁).andE₂

#print axioms shearFibre.scaled_integral
#print axioms shearFibre.scaled_unit
#print axioms shearFibre.scaled_forward
#print axioms shearFibre.scaled_backward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
