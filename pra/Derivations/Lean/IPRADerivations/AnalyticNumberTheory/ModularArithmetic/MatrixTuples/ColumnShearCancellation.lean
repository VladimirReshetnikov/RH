import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimeRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSum
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Radical cancellation with the actual shear multiplicities

Each residue label in a two-sided sum is weighted by the count
of shears solving its scaled Sylvester equation. It suffices for a polynomial
killing W to take a value on T with a scalar left multiple hI. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis
open PackedRectangle (horner scalarMatrix shearSum subst_shearSum shearSum_eq size)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData subst_cosetData)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q N b i j P W T D h y k z : PTm n} {F c : PTm 2}

def shearRadicalSum (c : PTm 2) (q N b i j z P W T h : PTm n) :=
  let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
  let x := cosetData i j (radicalData q N b) (Tuple.args q N one)
  shearSum (moved idx c) q P b (monus N b) W T h (pairT x z)

ipra_subst shearRadicalSum [subst_shearSum,subst_cosetData,subst_radicalData,Tuple.subst_args]

theorem shearRadicalSum_zero (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P (monus N b) (monus N b)))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] PackedRectangle.mul P (monus N b) (monus N b) (monus N b) D
      (horner F P (monus N b) T y k) ≐ scalarMatrix P (monus N b) h)
    (e : Γ ⊢[PRAAx] radicalCosetSum c q N b i j z ≐ scalarZero) :
    Γ ⊢[PRAAx] shearRadicalSum c q N b i j z P W T h ≐ scalarZero := by
  unfold shearRadicalSum
  refine (shearSum_eq _ q _ hp ht hw hs).eqTrans ?_
  exact (multiply_congr (.eqRefl _) e).eqTrans (multiply_zero_right _)

theorem vanishing_shear_sum (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P (monus N b) (monus N b)))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] PackedRectangle.mul P (monus N b) (monus N b) (monus N b) D
      (horner F P (monus N b) T y k) ≐ scalarMatrix P (monus N b) h)
    (v : Γ ⊢[PRAAx] vanishingRadicals c q N z)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total q N one)) :
    Γ ⊢[PRAAx] shearRadicalSum c q N b i j z P W T h ≐ scalarZero :=
  shearRadicalSum_zero hp ht hw hs (vanishingRadicals_at v hb hl hi hj)

#print axioms shearRadicalSum_zero
#print axioms vanishing_shear_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
