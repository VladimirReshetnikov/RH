import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarMatch
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepCoverage

/-! # Certifying deep support by local power traces

A residue is supported when some integral unit with that code has
the high power trace signature of a listed evaluation. The witness
does not depend on the family of splitting relations. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 28400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow rationalEvaluation
  subst_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L i x Y b : PTm n}

theorem resolvedFamily.highWitness (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one)
    (digits : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) Y ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G i x)))
    (code : Γ ⊢[PRAAx] deepCode p a m Y ≐ b) :
    Γ ⊢[PRAAx] deepWitness companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) b :=
  deepWitness.of_count iy code
    (resolvedFamily.highCount hp field prec row hm fam depth hi iy unit digits)

def scalarSample (G : PTm 2) (p a m h u R L x b i Y : PTm n) :=
  let sig := traceSignature p (signatureDepth a m h) m (m+a)
  lt i L ⋏ integralRect p Y m m ⋏ frameTest p m m (localPack p one m m Y) ≐ one ⋏
    sig Y ≐ sig (rationalEvaluation m h u R (inst2 G i x)) ⋏ deepCode p a m Y ≐ b

/-- One pair stores the prototype index and the local matrix. -/
def scalarSupport (G : PTm 2) (p a m h u R L x b : PTm n) :=
  Fm.ex (scalarSample G (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
    (Syn.shift u) (Syn.shift R) (Syn.shift L) (Syn.shift x) (Syn.shift b)
    (fstT (var 0)) (sndT (var 0)))

ipra_subst scalarSample [subst_integralRect,subst_frameTest,subst_localPack,subst_traceSignature,
  subst_signatureDepth,subst_rationalEvaluation,subst_inst2,subst_deepCode]
ipra_subst scalarSupport [Syn.shift_subst,Syn.subst_shift,subst_scalarSample,subst_fstT,subst_sndT]

theorem scalarSupport.of_sample (on : Γ ⊢[PRAAx] scalarSample G p a m h u R L x b i Y) :
    Γ ⊢[PRAAx] scalarSupport G p a m h u R L x b := by
  unfold scalarSupport
  ipra_witness (pairT i Y) using [subst_scalarSample,subst_fstT,subst_sndT]
  ipra_rw [fst_pair,snd_pair] using [subst_scalarSample]
  exact on

theorem scalarSupport.deepWitness (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a)
    (support : Γ ⊢[PRAAx] scalarSupport G p a m h u R L x b) :
    Γ ⊢[PRAAx] deepWitness companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) b := by
  unfold scalarSupport at support
  ipra_obtain ⟨hi,iy,unit,digits,code⟩ := support with [hp,field,prec,row,hm,fam,depth]
    using [Fermat.subst_prime,subst_isRatField,subst_signatureDepth,subst_unitBasisEigenrow,
      subst_resolvedFamily,subst_sharedDepth,subst_scalarSample,subst_deepWitness,subst_readingContext]
  exact resolvedFamily.highWitness hp field prec row hm fam depth hi iy unit digits code

#print axioms resolvedFamily.highWitness
#print axioms scalarSupport.of_sample
#print axioms scalarSupport.deepWitness

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
