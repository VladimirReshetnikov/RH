import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalTables
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePathChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMass

/-! # Matrices of the three local counts

Rows enumerate destinations. The starting vertex is paired with the persistent
parameter for each map. Return counts are read by column for multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NaturalHistogram (routed)
open RationalMatrixAlgebra
open GaussianPolynomialDeterminantTerms (cell)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j k m : PTm n}

def pathData (p t i x : PTm n) := pairT (lineIncidenceArgs p t i) x

def forwardIndex : PTm 2 :=
  let a := fstT (var 1)
  forwardData (fstT a) (fstT (sndT a)) (sndT (sndT a)) (pairT (var 0) (sndT (var 1)))

def returnIndex : PTm 2 := pairT (fstT (var 1)) (pairT (sndT (var 1)) (var 0))
def chartIndex : PTm 2 := pairT (fstT (var 1)) (pairT zero (pairT (var 0) (sndT (var 1))))

def forwardMatrix (r : PTm 2) (p t i m x : PTm n) :=
  naturalRows (oB (routed formBit r)) forwardIndex m m (pathData p t i x)

def returnMatrix (h : PTm 2) (p t i m z : PTm n) :=
  naturalColumns (returnColumn h) returnIndex m m (pathData p t i z)

def chartMatrix (g : PTm 2) (p t m y : PTm n) :=
  naturalRows (chartRow g) chartIndex m m (pairT (pw p t) y)

ipra_subst pathData [subst_lineIncidenceArgs]
ipra_subst forwardMatrix [subst_naturalRows,subst_pathData]
ipra_subst returnMatrix [subst_naturalColumns,subst_pathData]
ipra_subst chartMatrix [subst_naturalRows]

theorem forwardMatrix_row (r : PTm 2) (p t i x : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] naturalRow (oB (routed formBit r)) (forwardMatrix r p t i m x) m j
      (forwardData p t i (pairT j x)) := by
  refine naturalRows_read _ _ hj ?_
  ipra_eval [forwardIndex,pathData,lineIncidenceArgs,subst_forwardData]

theorem returnMatrix_column (h : PTm 2) (p t i z : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] naturalColumn (returnColumn h) (returnMatrix h p t i m z) m k
      (returnData p t i z k) := by
  refine naturalColumns_read _ _ hk ?_
  ipra_eval [returnIndex,pathData,returnData]

theorem chartMatrix_row (g : PTm 2) (p t y : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] naturalRow (chartRow g) (chartMatrix g p t m y) m j (chartData p t (pairT j y)) := by
  refine naturalRows_read _ _ hj ?_
  ipra_eval [chartIndex,chartData]

theorem chartMatrix_at (g : PTm 2) (p t y : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (chartMatrix g p t m y) j k ≐ natCode (chartCount g p t (pairT j y) k) :=
  (naturalRow_at (chartMatrix_row g p t y hj) hk).eqTrans (natCode_congr (chartRow_at _ _ _ _ _))

#print axioms forwardMatrix_row
#print axioms returnMatrix_column
#print axioms chartMatrix_row
#print axioms chartMatrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
