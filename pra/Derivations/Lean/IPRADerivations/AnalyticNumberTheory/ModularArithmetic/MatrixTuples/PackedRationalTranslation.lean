import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalSum

/-! # Testing a scalar translate for nilpotence at a finite place

An exact zero power over the rationals would be zero after reduction.
The matrix and the translating scalar only need denominators prime to
the residue characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd integralRect_matAdd zeroMat integralRect_zeroMat)
open RationalCyclicAction (power power_integral)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixAlgebra (matEq integralRect)
open RationalMatrixHorner (integralRect_scalarMat)
open RationalMatrixScaling (scalarMat)
open RationalPrimeDivisibility (scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A m a j : PTm n}

theorem localPack_nilpotent (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (nil : Γ ⊢[PRAAx] matEq (power A m j) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matrixPower (pw p k) m (localPack p k m m A) j ≐ zero :=
  ipra_chain [← localPack_power j hp hk ha,
    localPack_congr k hp (power_integral _ _ _ _ hp ha) (integralRect_zeroMat _ _ _ hp) nil,
    localPack_zero k m m hp]

theorem localPack_nilpotent_shift (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hs : Γ ⊢[PRAAx] integral p a)
    (nil : Γ ⊢[PRAAx] matEq (power (matAdd A (scalarMat a m) m m) m j) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matrixPower p m (add p m m (localPack p one m m A)
      (scalarMatrix p m (scalarResidue p one a))) j ≐ zero := by
  have h := integralRect_scalarMat m hp hs
  have e := localPack_nilpotent hp (le_refl one) (integralRect_matAdd _ _ _ _ _ hp ha h) nil
  ipra_rw [localPack_add one hp ha h,localPack_scalarMat (s := a) m hp (le_refl one),
    pw_one p] at e using [subst_matrixPower,subst_add,subst_scalarMatrix]
  exact e

#print axioms localPack_nilpotent
#print axioms localPack_nilpotent_shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
