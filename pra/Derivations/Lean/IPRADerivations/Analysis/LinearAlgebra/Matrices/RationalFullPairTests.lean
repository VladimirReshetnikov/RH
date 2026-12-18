import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComputedPairTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGroupedWeights

/-! # Pair comparisons for every output of a grouped matrix family

Apply the finite fiber estimate with the constant one mask. Pair
selection still skips zero contributions and treats the initial
label separately. The count condition on the labels supplies
positivity of the comparison scale. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict_at)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Family)
open GaussianMatrixEnergy (diagonalData mixedData mixedTerms)
open RationalClearedSums (weightSum pairBound)
open RationalFiniteSum (denominator)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem total_unmasked (U : PTm 2) (M y z : PTm n) :
    Γ ⊢[PRAAx] total U one M y z ≐ ap2 (sumF U) M y := by
  unfold total
  ipra_sum_lin on M [hi]
  ipra_rw [restrict_at]
  rw [SumTactics.inst2_one]
  exact one_mul _

namespace PairData

structure Scan (n : ℕ) where
  program : PairData
  rows : PTm n
  labels : PTm n
  size : PTm n
  normalizer : PTm n
  scale : PTm n
  input : PTm n

def Scan.full (p : Scan n) (mixed : Bool) (tag X : PTm 2)
    (s N M K z y A C : PTm n) :=
  p.program.estimates mixed tag X one (identityMat s) s N M K p.rows p.labels p.size
    p.normalizer p.scale p.input z y zero A C

variable {p : Scan n} {tag X : PTm 2} {s N M K z y A C : PTm n}

theorem Scan.positive {mixed : Bool} (h : Γ ⊢[PRAAx] p.full mixed tag X s N M K z y A C) :
    Γ ⊢[PRAAx] le one p.scale :=
  le_trans (pw_one_le h.andE₁.andE₂.andE₁ _) h.andE₁.andE₂.andE₂.andE₁

theorem Scan.diagonal (h : Γ ⊢[PRAAx] p.full false tag X s N M K z y A C) :
    let F := diagonalBody (byOutput tag X)
    let x := diagonalData s K (groupData N s z y)
    Γ ⊢[PRAAx] le (A*weightSum F M x) (denominator F M x*C) := by
  have r := Family.bound (Scan.positive h) (squares_test (sym s) (pivots s) h)
  exact le_congr (congrMul (.eqRefl _) (total_unmasked _ _ _ _)) (.eqRefl _) r

theorem Scan.mixed (cover : Γ ⊢[PRAAx] allLabels tag M N K z)
    (h : Γ ⊢[PRAAx] p.full true tag X s N M K z y A C) :
    let F := mixedTerms (byOutput tag X)
    let x := mixedData s K (groupData N s z y)
    Γ ⊢[PRAAx] le (A*weightSum F M x) (denominator F M x*C) := by
  have r := Family.bound (Scan.positive h) (mixed_test (sym s) (pivots s) cover h)
  exact le_congr (congrMul (.eqRefl _) (total_unmasked _ _ _ _)) (.eqRefl _) r

#print axioms Scan.diagonal
#print axioms Scan.mixed

end PairData

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
