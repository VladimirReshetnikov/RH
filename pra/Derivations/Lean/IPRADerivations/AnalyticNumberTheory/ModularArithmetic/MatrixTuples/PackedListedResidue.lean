import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift

/-! # Evaluating the signature filter on an integral representative

A high residue determines both the unit test at the prime and the
power signature at full precision. Thus the filter keeps the entire
input weight at the code of any matching integral unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 25200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (subst_contains)
open RationalMatrixAlgebra (integralRect subst_condVal)
open RationalMatrixValuation (traceSignature traceSignature_eq_of_modAt lowerAt)
open RationalSplitColumn (rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2} {p a m h u R x j L X Y : PTm n}

theorem listedValue.eq_of_code (G : PTm 2) (L z D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (code : Γ ⊢[PRAAx] localPack p (signatureDepth a m h) m m X ≐
      localPack p (signatureDepth a m h) m m Y) :
    Γ ⊢[PRAAx] listedValue G p a m h L z X D ≐ listedValue G p a m h L z Y D := by
  have e := modAt_of_localPack_eq hp ix iy code
  have pos := le_trans (pieceDepth_pos (Γ := Γ) a) (le_trans (le_add_right _ _) (signatureDepth_ge a m h))
  have unit := localPack_eq_of_modAt hp ix iy (lowerAt pos e)
  have digits := traceSignature_eq_of_modAt (m+a) hp ix iy e
  dsimp only [listedValue]
  ipra_rw [unit,digits] using [subst_condVal,subst_eqb,subst_frameTest,subst_contains]

theorem listedWeights_at_code (G W : PTm 2) (a h u R x L w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (iy : Γ ⊢[PRAAx] integralRect p Y m m) :
    let z := readingContext p a m h u R x
    let i := localPack p (signatureDepth a m h) m m Y
    Γ ⊢[PRAAx] inst2 (listedWeights G W) i (listedArgs L z w) ≐
      listedValue G p a m h L z Y (inst2 W i w) := by
  intro z i
  have val := listedWeights_at (Γ := Γ) G W p a m h u R x L w i
  dsimp only at val
  ipra_rw [deepLifts_at_signature] at val using [subst_listedValue]
  have code := localPack_rationalLift_self hp (localPack_lt (signatureDepth a m h) m m Y hp)
  exact val.eqTrans (listedValue.eq_of_code G L z (inst2 W i w) hp
    (integral_rationalLift (pw p (signatureDepth a m h)) m m i hp) iy code)

theorem listedWeights.hit (W : PTm 2) (w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j L)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one)
    (eq : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) Y ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G j x))) :
    let z := readingContext p a m h u R x
    let i := localPack p (signatureDepth a m h) m m Y
    Γ ⊢[PRAAx] inst2 (listedWeights G W) i (listedArgs L z w) ≐ inst2 W i w :=
  (listedWeights_at_code G W a h u R x L w hp iy).eqTrans (listedValue.hit _ hj unit eq)

#print axioms listedValue.eq_of_code
#print axioms listedWeights_at_code
#print axioms listedWeights.hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
