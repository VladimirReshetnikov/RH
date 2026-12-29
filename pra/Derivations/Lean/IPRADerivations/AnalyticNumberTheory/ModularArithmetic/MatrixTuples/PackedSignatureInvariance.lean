import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedInvariance

/-! # The selected row depends only on the trace class or the high code

The unit test and the trace digits determine the rejection bit and
the lookup itself. Consequently replacing a matrix by the canonical
lift of its code preserves the chosen row, even for repeated keys. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (band)
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (subst_contains subst_lookup)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect subst_condVal)
open RationalMatrixValuation (traceSignature traceSignature_eq_of_modAt lowerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m h A B : PTm n}

theorem signatureIndex.eq_of_data (G : PTm 2) (L z : PTm n)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m A) ≐
      frameTest p m m (localPack p one m m B))
    (digits : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) A ≐
      traceSignature p (signatureDepth a m h) m (m+a) B) :
    Γ ⊢[PRAAx] signatureIndex G p a m h L z A ≐ signatureIndex G p a m h L z B := by
  dsimp only [signatureIndex,listedBit,band]
  ipra_rw* [unit,digits] using [subst_condVal,subst_eqb,subst_contains,subst_lookup]

theorem signatureIndex.eq_of_traces (G : PTm 2) (a h L z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] signatureIndex G p a m h L z A ≐ signatureIndex G p a m h L z B :=
  signatureIndex.eq_of_data G L z (frameTest_eq_of_traces hp ia ib tr)
    (sameTraces.signature p (signatureDepth a m h) (m+a) hm tr)

theorem signatureIndex.eq_of_code (G : PTm 2) (L z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (code : Γ ⊢[PRAAx] localPack p (signatureDepth a m h) m m A ≐
      localPack p (signatureDepth a m h) m m B) :
    Γ ⊢[PRAAx] signatureIndex G p a m h L z A ≐ signatureIndex G p a m h L z B := by
  have e := modAt_of_localPack_eq hp ia ib code
  have unit := localPack_eq_of_modAt hp ia ib (lowerAt (signatureDepth_pos a m h) e)
  refine signatureIndex.eq_of_data G L z ?_ (traceSignature_eq_of_modAt (m+a) hp ia ib e)
  ipra_rw [unit] using [subst_frameTest]

theorem signatureIndex.at_code (G : PTm 2) (a h L z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m) :
    let i := localPack p (signatureDepth a m h) m m A
    Γ ⊢[PRAAx] signatureIndex G p a m h L z (inst2 deepLifts i (listedLiftArgs p a m h)) ≐
      signatureIndex G p a m h L z A := by
  intro i
  ipra_rw [deepLifts_at_signature] using [subst_signatureIndex]
  exact signatureIndex.eq_of_code G L z hp
    (integral_rationalLift (pw p (signatureDepth a m h)) m m i hp) ia
    (localPack_rationalLift_self hp (localPack_lt (signatureDepth a m h) m m A hp))

#print axioms signatureIndex.eq_of_data
#print axioms signatureIndex.eq_of_traces
#print axioms signatureIndex.eq_of_code
#print axioms signatureIndex.at_code

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
