import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseMask
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMassMaskRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedColumn

/-! # Reading the filtered coarse integrals from a weight column

Each row tests the inverse word of one tuple rank. The entries of
the matrix depend only on the list and the residue, so the same
matrix evaluates every choice of weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open PackedRectangle (massData subst_massData keyArgs subst_keyArgs coarseMask coarseMask_cases
  coarseMask_independent rawWeight rawWeight_at readingContext coarseIntegral deepLifts
  listedWeights listedLiftArgs listedArgs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalFiberSum (readsMask maskMatrix columnWeight columnWeight_at)
open RationalMatrixAlgebra (matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i : PTm n}

private def coarseTemplate (G : PTm 2) : PTm 3 :=
  let b := fstT (var 2)
  let p := fstT (fstT b)
  let a := sndT (fstT b)
  let m := fstT (sndT b)
  let h := sndT (sndT b)
  let L := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  inst2 G (var 1) (keyArgs p a m h zero (tupleDual p m (var 0)) L x zero)

private theorem coarseTemplate_at (G : PTm 2) (p a m h L x i k : PTm n) :
    Γ ⊢[PRAAx] inst3 (coarseTemplate G) i k (massData p a m h L x) ≐
      inst2 G k (keyArgs p a m h zero (tupleDual p m i) L x zero) := by
  ipra_eval! [coarseTemplate,massData,subst_inst2,subst_keyArgs,subst_tupleDual]

def coarseRow (G : PTm 2) := coarseTemplate (coarseMask G)

theorem coarseRow_at (G : PTm 2) (p a m h L x i k : PTm n) :
    Γ ⊢[PRAAx] inst3 (coarseRow G) i k (massData p a m h L x) ≐
      inst2 (coarseMask G) k (keyArgs p a m h zero (tupleDual p m i) L x zero) :=
  coarseTemplate_at (coarseMask G) p a m h L x i k

theorem coarseRow_reads (G : PTm 2) (p a m h L x i N W : PTm n) :
    Γ ⊢[PRAAx] readsMask (coarseRow G) (coarseMask G) (rawWeight columnWeight) i N
      (massData p a m h L x) (keyArgs p a m h zero (tupleDual p m i) L x W) W := by
  unfold readsMask
  ipra_enter [_hk] using [Bit,subst_inst3,subst_inst2,subst_cell,subst_massData,subst_keyArgs,
    subst_tupleDual]
  ipra_scope k _ _ shifting [p,a,m,h,L,x,i,W]
  let j := tupleDual p' m' i'
  refine .andI ((coarseRow_at G p' a' m' h' L' x' i' k).eqTrans
    (coarseMask_independent G p' a' m' h' zero j L' x' zero W' k)) ?_
  exact .andI (coarseMask_cases G p' a' m' h' zero j L' x' W' k)
    ((rawWeight_at columnWeight p' a' m' h' zero j L' x' W' k).eqTrans (columnWeight_at W' k))

theorem coarseRow_product (G : PTm 2) (a h L u R x N W : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let v := readingContext p a m h u R x
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] cell (matMul (maskMatrix (coarseRow G) M N (massData p a m h L v)) W M N one) i zero ≐
      coarseIntegral deepLifts (listedWeights G columnWeight) p m N (listedLiftArgs p a m h)
        (listedArgs L v W) (tupleDual p m i) := by
  intro v M
  exact (RationalFiberSum.readsMask.product hi (coarseRow_reads G p a m h L v i N W)).eqTrans
    (PackedRectangle.coarseIntegral.masked G columnWeight p a m h zero (tupleDual p m i) L u R x W N).eqSymm

#print axioms coarseRow_at
#print axioms coarseRow_reads
#print axioms coarseRow_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
