import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicDivisor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicEvaluation

/-! # Cyclic slot witnesses before clearing the relative degree

One tests a cyclic operator in the actual dimension. Repeating
it supplies the action in the larger dimension used to clear
the norm readings.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (difference copies divisor power orbitSum copied_cost integral_copies
  period_copies orbit_zero_of_period subst_orbitSum subst_difference)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixAlgebra (integralRect identityMat matEq subst_matEq subst_integralRect)
open RationalPrimeValuation (nonzero value subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p m U x i e P V k : PTm n} {z : ZT n}

def cyclicData (ℓ q p m U x i e : PTm n) :=
  le one i ⋏ le e two ⋏ integralRect ℓ U m m ⋏
  nonzero (determinant (difference U m) m) ⋏
  (matEq (power U m (pred q)) (identityMat m) m m ⋎
   matEq (power U m (pred p)) (identityMat m) m m) ⋏
  integral ℓ (divisor ℓ U m x (pw two ℓ) e i)

def cyclicTest (ℓ q p m U x i e : PTm n) := nonzero x ⋏ cyclicData ℓ q p m U x i e

def cyclicEvidence (ℓ q p k V e : PTm n) (z : ZT n) :=
  le e two ⋏ integralRect ℓ V k k ⋏
  (matEq (orbitSum V k (pred q)) (zeroMat k k) k k ⋎
   matEq (orbitSum V k (pred p)) (zeroMat k k) k k) ⋏
  zle (ZT.ofNat (pw two ℓ)*z)
    (ZT.ofNat k+ZT.ofNat (pw two ℓ*two*e)*value ℓ (determinant (difference V k) k))

theorem evidence_of_copies (hl : Γ ⊢[PRAAx] prime ℓ)
    (test : Γ ⊢[PRAAx] cyclicTest ℓ q p m U x i e)
    (bound : Γ ⊢[PRAAx] zle z (ZT.ofNat P*value ℓ x))
    (size : Γ ⊢[PRAAx] k ≐ m*P) (op : Γ ⊢[PRAAx] V ≐ copies U m P) :
    Γ ⊢[PRAAx] cyclicEvidence ℓ q p k V e z := by
  unfold cyclicTest cyclicData at test
  ipra_rcases test as ⟨hx,hi,he,int,free,period,cost⟩
  have total := copied_cost P hl int free hx hi cost
  have nz := total.andE₁
  unfold cyclicEvidence
  refine .andI he (.andI ?_ (.andI ?_ ?_))
  · ipra_rw [size,op] using [subst_integralRect]
    exact integral_copies P hl int
  · ipra_rw [size,op] using [subst_matEq,subst_zeroMat,subst_orbitSum]
    ipra_cases period as [hq,hp] with [nz]
    · exact .orI₁ (orbit_zero_of_period (period_copies P hq) nz)
    · exact .orI₂ (orbit_zero_of_period (period_copies P hp) nz)
  · ipra_rw [size,op] using [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,subst_value,
      subst_determinant,subst_difference]
    change Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*z)
      (ZT.ofNat (m*P)+ZT.ofNat (pw two ℓ*two*e)*
        value ℓ (determinant (difference (copies U m P) (m*P)) (m*P)))
    ipra_zle zsl total.andE₂ + 𝔞 (pw two ℓ)*zsl bound

#print axioms evidence_of_copies

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
