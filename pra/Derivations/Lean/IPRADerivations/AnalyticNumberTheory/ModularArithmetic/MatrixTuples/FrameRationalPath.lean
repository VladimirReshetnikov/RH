import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLiftedObstruction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalPrecision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalTranslation

/-! # Scalar translates of rational matrices detected by a raising path

It suffices to identify the matrix with a nonempty raising path to
any positive precision, ending in an invertible map between the two
lattices. All powers of all integral translates are then nonzero
already over the rationals. Only a second coordinate is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd zeroMat)
open RationalCyclicAction (power)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixAlgebra (matEq integralRect)
open RationalMatrixScaling (scalarMat)
open RationalPrimeDivisibility (scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i x k A B C R a t : PTm n} {U : PTm 2}

theorem liftedPath_residue (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k)
    (loc : Γ ⊢[PRAAx] localPack p t m m A ≐
      mul (pw p t) m m m (liftedPath U (pw p t) p m i x k) B) :
    Γ ⊢[PRAAx] localPack p one m m A ≐
      mul p m m m (raisedWord U p m i x k) (changeBase (pw p t) p m m B) := by
  have hq := le_trans hp.andE₁ (le_base_pw ht)
  have div := Common.dvd_pw p ht
  exact ipra_chain [← localPack_mod_prime hp ht ha,changeBase_eq _ _ _ _ loc,
    changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) (le_trans Common.one_le_two hq) div,
    mul_eq _ _ _ _ (liftedPath_reduce hp.andE₁ hi hq div steps) (.eqRefl _)]

theorem liftedPath_translate_nonzero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one t) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hs : Γ ⊢[PRAAx] integral p a)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k)
    (loc : Γ ⊢[PRAAx] localPack p t m m A ≐
      mul (pw p t) m m m (liftedPath U (pw p t) p m i x k) B)
    (square : let Q := pw p t
      let Δ := lineScale Q m i p
      Γ ⊢[PRAAx] mul Q m m m Δ B ≐ mul Q m m m C Δ)
    (inv : Γ ⊢[PRAAx] mul (pw p t) m m m B R ≐ unit (pw p t) m) :
    Γ ⊢[PRAAx] neg (matEq (power (matAdd A (scalarMat a m) m m) m j) (zeroMat m m) m m) := by
  have hq := le_trans hp.andE₁ (le_base_pw ht)
  have div := Common.dvd_pw p ht
  have red := raisingSteps_reduce hp.andE₁ hi (le_trans Common.one_le_two hq) div
    (formSteps_lift hp.andE₁ hq div steps)
  have nz := raisedWord_shift_ne_zero (scalarResidue p one a) j hp hm hi red.andE₁
    (lineScale_preserves hp.andE₁ hi hq div square) (changeBase_right_inverse hp.andE₁ hq div inv)
  have e := liftedPath_residue hp ht hi ha steps loc
  ipra_enter [nil] with [hp,ha,hs,nz,e]
  have h := localPack_nilpotent_shift hp ha hs nil
  ipra_rw [e] at h using [subst_matrixPower,subst_add]
  exact nz.impE h

#print axioms liftedPath_residue
#print axioms liftedPath_translate_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
