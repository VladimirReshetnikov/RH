import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral

/-! # Coverage of all retained weights

An arbitrary list of signed values can be filtered at the trace
precision. The resulting table automatically satisfies the support
condition for the chart integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 27500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (contains_cases)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (integralRect subst_integralRect wellFormedRect subst_wellFormedRect condVal_one condVal_zero)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixValuation (traceSignature)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L x Y : PTm n}

theorem listedValue.cover (D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m) :
    let z := readingContext p a m h u R x
    Γ ⊢[PRAAx] listedValue G p a m h L z Y D ≐ scalarZero ⋎
      splitCount companionCoefficients (localFamily G) (sharedTests G H) p a m L z Y ≐ one := by
  intro z
  ipra_cases (eq_or_ne (frameTest p m m (localPack p one m m Y)) one) as [unit,off]
    with [hp,field,prec,row,hm,fam,depth,iy]
  · let b := traceSignature p (signatureDepth a m h) m (m+a) Y
    ipra_cases (contains_cases (highKey G) L z b) as [miss,hit]
      with [hp,field,prec,row,hm,fam,depth,iy,unit]
    · exact .orI₁ ((condVal_one (eqb_of_eq unit)).eqTrans (condVal_zero miss))
    ipra_obtain ⟨hj,eq⟩ := highKey.spec hit
    exact .orI₂ (resolvedFamily.highCount hp field prec row hm fam depth hj iy unit eq)
  exact .orI₁ (condVal_zero (eqb_of_ne off))

theorem listedLift.shape (a m h i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let X := inst2 deepLifts i (listedLiftArgs p a m h)
    Γ ⊢[PRAAx] integralRect p X m m ⋏ wellFormedRect X m m := by
  dsimp only
  ipra_rw [deepLifts_at_signature] using [subst_integralRect,subst_wellFormedRect]
  exact .andI (integral_rationalLift _ _ _ _ hp) (wellFormed_rationalLift _ _ _ _)

theorem listedWeights.support (W : PTm 2) (N w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) :
    let z := readingContext p a m h u R x
    Γ ⊢[PRAAx] weightedSupport companionCoefficients (localFamily G) (sharedTests G H)
      deepLifts (listedWeights G W) p a m L z N (listedLiftArgs p a m h) (listedArgs L z w) := by
  dsimp only [weightedSupport]
  ipra_enter [_hi] with [hp,field,prec,row,hm,fam,depth] using [Fermat.subst_prime,subst_isRatField,
    subst_signatureDepth,subst_unitBasisEigenrow,subst_resolvedFamily,subst_sharedDepth,
    subst_inst2,subst_listedArgs,subst_readingContext,subst_scalarZero,subst_wellFormedRect,
    subst_listedLiftArgs,subst_splitCount]
  ipra_scope i _ Δ shifting [p,a,m,h,u,R,x,L,w]
  have val := listedWeights_at (Γ := Δ) G W p' a' m' h' u' R' x' L' w' i
  ipra_obtain ⟨iy,wf⟩ := listedLift.shape a' m' h' i hp
  have test := listedValue.cover (inst2 W i w') hp field prec row hm fam depth iy
  ipra_cases test as [off,on] with [val,wf]
  · exact .orI₁ (val.eqTrans off)
  exact .orI₂ (.andI wf on)

#print axioms listedValue.cover
#print axioms listedLift.shape
#print axioms listedWeights.support

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
