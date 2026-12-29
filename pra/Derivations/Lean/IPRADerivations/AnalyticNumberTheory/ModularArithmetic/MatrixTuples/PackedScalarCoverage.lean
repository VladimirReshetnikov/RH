import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedFamily
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCompanion

/-! # Certifying a residue class using a local matrix

Use the selected representative's relation on a single matrix
over the local coordinates. No similarity matrix or lift of this
matrix to the block algebra is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L i x Y : PTm n}

theorem resolvedFamily.scalarCount (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one)
    (digits : Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m (m+a) Y ≐
      traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u R (inst2 G i x)))
    (kill :
      let w := readingContext p a m h u R x
      let j := splitOwner (localFamily G) p a m L w i
      Γ ⊢[PRAAx] relationAt p a m h u R (inst2 H j x) (inst2 G i x) Y) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) Y ≐ one := by
  let w := readingContext p a m h u R x
  let j := splitOwner (localFamily G) p a m L w i
  have tab := resolvedFamily.accepted hp field prec row hm fam depth
  refine splitCount_of_key hp (acceptedTable.integrals tab) hi iy unit ?_ ?_
  · unfold splitKey
    ipra_rw [localFamily_at G p a m h u R x i] using [subst_traceSignature]
    exact digits.eqSymm
  ipra_obtain ⟨hj,key,_⟩ := splitOwner_spec (localFamily G) p a m w hi
  ipra_obtain ⟨width,high,deep,long⟩ := sharedDepth.bounds hj hi depth
  ipra_obtain ⟨ia,ma,out⟩ := resolvedFamily.row fam hj
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  have test := resolved_scalar_reading hp field (le_trans (le_add_right _ _) prec) row hm
    ia ib ma mb out width high deep long (localFamily_key key) iy digits kill
  dsimp only [splitData]
  ipra_rw [sharedTests_at G H p a m h u R x j] using [subst_polynomialChoice,subst_fstT,subst_sndT]
  ipra_rw* [fst_pair,snd_pair] using [subst_polynomialChoice,subst_fstT,subst_sndT]
  exact test.andE₂

#print axioms resolvedFamily.scalarCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
