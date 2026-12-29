import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarRelationDepth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarCoverage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTracePrecision

/-! # Certifying local coverage by a finite trace signature

The matching index supplies the high precision comparison. The test
itself may belong to another index chosen at the coarser precision.
A common depth bound handles every such pair of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixValuation (traceSignature traceSignature_lower)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L i x Y : PTm n}

theorem resolvedFamily.highCount (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one)
    (digits : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) Y ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G i x))) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) Y ≐ one := by
  let w := readingContext p a m h u R x
  ipra_obtain ⟨hj,_,_⟩ := splitOwner_spec (localFamily G) p a m w hi
  ipra_obtain ⟨_,_,_,long⟩ := sharedDepth.bounds hj hi depth
  ipra_obtain ⟨_,_,out⟩ := resolvedFamily.row fam hj
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  have kill := relationAt.of_signature hp field.andE₁ prec row ib mb out.andE₁ long iy digits
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib
  have base := signatureDepth_ge (Γ := Γ) a m h
  exact resolvedFamily.scalarCount hp field (le_trans base prec) row hm fam depth hi iy unit
    (traceSignature_lower hp iy iv (le_trans (le_add_right _ _) base) digits) kill

#print axioms resolvedFamily.highCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
