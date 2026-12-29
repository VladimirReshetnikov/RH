import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLatticeComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResolvedSamples

/-! # A sample criterion with no independently supplied central weight

The coarse comparison and the lattice comparison use the same list
of matrices and the same signed weights. Both precisions are explicit
once the operator pair, depth and prototype count are fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pieceDepth pieceModulus subst_pieceModulus signatureWeight localFamily
  sharedTests readingContext resolvedFamily sharedDepth matchingSupport orbitWeight
  orbitArgs subst_orbitArgs standardWeights standardArgs subst_standardArgs coarseIntegral
  subst_coarseIntegral subst_pieceLimit)
open Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow splitAtEveryPrecision)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B H K J W : PTm 2}
  {q p d f l s X Y j r t a L x N y w E v h k R T : PTm n}

def coarseComparison (K W : PTm 2) (q p d f l s X Y j r t N y w T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    near (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (coarseIntegral K W (Syn.shift q) (Syn.shift d) (Syn.shift N) (Syn.shift y) (Syn.shift w)
        (tupleDual (Syn.shift q) (Syn.shift d) (var 0))) (Syn.shift T))

ipra_subst coarseComparison [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_near,
  subst_fixedTrace,subst_coarseIntegral,subst_tupleDual]

theorem coarseComparison.atIndex {b : PTm n}
    (e : Γ ⊢[PRAAx] coarseComparison K W q p d f l s X Y j r t N y w T)
    (hb : Γ ⊢[PRAAx] lt b (Tuple.total q d one)) :
    Γ ⊢[PRAAx] near (fixedTrace q p d f l s X Y j r t b)
      (coarseIntegral K W q d N y w (tupleDual q d b)) T := by
  ipra_elim e at b with [hb] using [coarseComparison,Tuple.subst_total,subst_near,
    subst_fixedTrace,subst_coarseIntegral,subst_tupleDual]

theorem sampleErrors.of_comparisons (hp : Γ ⊢[PRAAx] prime q) (ht : Γ ⊢[PRAAx] le one T)
    (coarse : Γ ⊢[PRAAx] coarseComparison K W q p d f l s X Y j r t N y w (two*T))
    (cells : Γ ⊢[PRAAx] latticeComparison F G B K W q a d L x N y w (cellPrecision q a d L (two*T))) :
    Γ ⊢[PRAAx] sampleErrors F (orbitWeight (standardWeights K W)) G B K W
      q p d f l s X Y j r t a L x N y w (orbitArgs (pieceModulus q a) d (standardArgs q a d N y w))
      scalarOne T := by
  unfold sampleErrors
  ipra_enter [hv] with [hp,ht,cells,coarse] using [Fermat.subst_prime,
    subst_coarseComparison,subst_latticeComparison,
    subst_cellPrecision,subst_near,subst_fixedTrace,subst_coarseIntegral,subst_tupleDual,
    subst_chartError,subst_orbitArgs,subst_pieceModulus,subst_standardArgs,subst_scalarOne,subst_pieceLimit]
  ipra_scope b _ _ shifting [q,d]
  have second := latticeComparison.error (tupleDual q' d' b) hp
    (Common.one_le_mul _ _ Common.one_le_two ht) cells
  exact .andI (coarseComparison.atIndex coarse hv) second

theorem traceApproximation_of_latticeComparison (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision q E v h)
    (support : Γ ⊢[PRAAx] matchingSupport G K J q E v d h L x N y)
    (coarse : Γ ⊢[PRAAx] coarseComparison (localFamily K) W q p d f l s X Y j r t N
      (readingContext q a d h v R y) w (two * traceScale q p d f l s X Y j r t))
    (cells : Γ ⊢[PRAAx] latticeComparison companionCoefficients (localFamily G) (sharedTests G H)
      (localFamily K) W q a d L (readingContext q a d h v R x) N (readingContext q a d h v R y) w
      (cellPrecision q a d L (two * traceScale q p d f l s X Y j r t))) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (massEntries (unitDensity (signatureWeight (orbitWeight (standardWeights (localFamily K) W))))
        (splitTerms (localFamily G) (sharedTests G H))) q p d f l s X Y j r t := by
  have ht := traceScale_pos (Γ := Γ) q p d f l s X Y j r t
  have e := sampleErrors.of_comparisons hf.andE₂.andE₂ ht coarse cells
  exact traceApproximation_of_matching (D := standardWeights (localFamily K) W)
    (C := scalarOne) (u := standardArgs q a d N (readingContext q a d h v R y) w)
    hf alg prec row hd fam depth split support e

#print axioms coarseComparison.atIndex
#print axioms sampleErrors.of_comparisons
#print axioms traceApproximation_of_latticeComparison

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
