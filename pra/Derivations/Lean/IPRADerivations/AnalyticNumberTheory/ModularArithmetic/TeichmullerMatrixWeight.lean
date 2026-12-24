import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeightIndex

/-! # Evaluating a matrix character at a lifted root

The matrix only depends on the discrete logarithm modulo q, the
chosen action and its exponent. Precision enters when the matrix
acts on an approximate eigenvector. Multiples of q contribute zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power subst_power)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_power)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixValuation (regular_power acts acts_power acts_scale acts_rem)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg inRegAlg_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h v T U m r E e : PTm n}

def matrixWeight (q v T m t : PTm n) :=
  scaleMat (natCode (mask q t)) (power T m (v * primitiveLog q t)) m m
ipra_subst matrixWeight [subst_scaleMat,subst_natCode,subst_mask,subst_power,subst_primitiveLog]

theorem matrix_integer (q v t : PTm n) (ht : Γ ⊢[PRAAx] integerRect T m m) :
    Γ ⊢[PRAAx] integerRect (matrixWeight q v T m t) m m :=
  integer_scale _ (integer_power _ ht)

theorem matrix_regular (q v t : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (ht : Γ ⊢[PRAAx] inRegAlg E e m T) :
    Γ ⊢[PRAAx] inRegAlg E e m (matrixWeight q v T m t) :=
  inRegAlg_scale _ (regular_power _ alg ht)

theorem matrix_acts (t : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h)
    (hv : Γ ⊢[PRAAx] le one v) (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (hu : Γ ⊢[PRAAx] integralRect q U m r)
    (hit : Γ ⊢[PRAAx] acts q k T U m r (root q k (primitiveSeed q) h)) :
    Γ ⊢[PRAAx] acts q k (matrixWeight q v T m t) U m r (pw t (liftExponent q k (h*v))) :=
  acts_rem hq hu (weight t hq hk hh hv) (acts_scale _ hq (acts_power _ hq ht hit))

#print axioms subst_matrixWeight
#print axioms matrix_integer
#print axioms matrix_regular
#print axioms matrix_acts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
