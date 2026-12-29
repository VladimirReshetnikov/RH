import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearEffect
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEffectSum

/-! # Realizing a finite shear in the full integral action

Use the word z and its label R on one summand and their negative
transposes on the dual. The global matrix is obtained from the same
rational patch at every prime. Only the perturbation of the action
modulo p is specified by the label. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt)
open RationalRadicalConjugacy (embed subst_embed)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e A K L m b B C D U R z P Q V W M H d : PTm n}

def pairedLift (q M m b r P Q V W B U z : PTm n) :=
  let X := embed B U (rationalLift q b r z) m b r
  chartSum P Q V W X (dualMove X m) M m m

ipra_subst pairedLift [subst_chartSum,subst_dualMove,subst_embed,subst_rationalLift]

theorem frameMove_ambient_effect (hp : Γ ⊢[PRAAx] prime p)
    (frame : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (kl : Γ ⊢[PRAAx] modAt p (a+(a+one))
      (matMul (GaussianRationalRowIndependence.transpose K m m) L m m m) (identityMat m) m m)
    (charts : Γ ⊢[PRAAx] disjointCharts p P Q V W M m m)
    (j : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H K P Q M m)
    (l : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H L V W M m) :
    let r := monus m b
    let X := pairedLift (pw p (a+one)) M m b r P Q V W B U z
    let Y := pairedLift p M m b r P Q V W B U R
    Γ ⊢[PRAAx] shearEffect p a one H X Y M := by
  dsimp only [shearFrame] at frame
  ipra_obtain ⟨_,_,f,ik,corner,_⟩ := frame
  have h := frameMove_paired_effect hp ik il f corner kl move
  have u := shearEffect.combine hp charts j l h.andE₁ h.andE₂
  dsimp only [pairedLift]
  exact u

theorem frameMove_realize (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] neg (dvd p d))
    (ih : Γ ⊢[PRAAx] integerRect H M M)
    (frame : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (kl : Γ ⊢[PRAAx] modAt p (a+(a+one))
      (matMul (GaussianRationalRowIndependence.transpose K m m) L m m m) (identityMat m) m m)
    (charts : Γ ⊢[PRAAx] disjointCharts p P Q V W M m m)
    (j : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H K P Q M m)
    (l : Γ ⊢[PRAAx] chartAction p (a+(a+one)) H L V W M m) :
    let r := monus m b
    let X := pairedLift (pw p (a+one)) M m b r P Q V W B U z
    let Y := pairedLift p M m b r P Q V W B U R
    let T := movedAction H (patchMove p a one d X M) M
    Γ ⊢[PRAAx] integerRect T M M ⋏ modAt p one T (matMul H (RationalRadicalConjugacy.shear Y M) M M M) M M := by
  have h := frameMove_ambient_effect hp frame move il kl charts j l
  dsimp only at h ⊢
  have result := shearEffect.realize hp (le_refl one) hd ih h
  exact result

#print axioms frameMove_ambient_effect
#print axioms frameMove_realize

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
