import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisOrthogonalUnits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # Integer coordinates for the short basis in the filling space

Each local frame measures the same list of columns. The rectangular
readout of this list has denominator one entrywise, and its Euclidean
column bound uses exactly the original source metric. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalCyclicAction (bound)
open RationalFullRankSolver (fullColumns full_of_left_inverse full_columns_mul)
open RationalIdentityMetric (sym)
open RationalIndependentColumns (cap_metric_congr columnCap column_cap_mul metric_left)
open RationalIntegralBlocks (integerRect rectTests integer_of_rectTests)
open RationalLocalLattice (width_le)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (positivePivots_congr_matEq)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalReferenceGram (full_of_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S q c k f h a z B s V r : PTm n}

theorem readout_at_prime (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (test : Γ ⊢[PRAAx] integralRect p (matMul (unitTest p S q c k f z B) V s s r) s r) :
    let b := readoutRows S q c f z B
    Γ ⊢[PRAAx] integralRect p (matMul (unitReadout S q c k f z B) V b s r) b r := by
  intro b
  ipra_rw [dim] at test using [subst_integralRect,subst_matMul]
  ipra_rw [dim] using [subst_integralRect,subst_matMul]
  exact readout_integral hp (width_le (full_of_cell S q c hc ht).andE₂.andE₂) test

theorem integer_readout (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (tests : Γ ⊢[PRAAx] simultaneous S q c k f z B s V r) :
    let b := readoutRows S q c f z B
    Γ ⊢[PRAAx] integerRect (matMul (unitReadout S q c k f z B) V b s r) b r := by
  dsimp only
  apply integer_of_rectTests
  unfold rectTests
  ipra_enter [_limit,hp] with [hc,ht,dim] using [subst_tableSize,subst_familyAt,subst_length,
    subst_sumWidth,subst_readoutRows,subst_unitReadout,subst_matMul]
  exact readout_at_prime hp hc ht dim (tests.allOpen.wk.wk.impE hp)

theorem measured_columns {U : PTm n} (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (ind : Γ ⊢[PRAAx] fullColumns V s r)
    (cap : Γ ⊢[PRAAx] columnCap (sumMetric S q c (pw (succ z) f * B)) V s r U)
    (tests : Γ ⊢[PRAAx] simultaneous S q c k f z B s V r) :
    let b := readoutRows S q c f z B
    let Y := matMul (unitReadout S q c k f z B) V b s r
    Γ ⊢[PRAAx] fullColumns Y b r ⋏ integerRect Y b r ⋏ columnCap (identityMat b) Y b r U := by
  intro b Y
  have gram := matEq_symm (unit_gram k hc ht dim)
  have piv := positivePivots_congr_matEq gram (positive_sum_metric hc ht dim).andE₂
  have full := full_of_left_inverse (metric_left _ _ _ _ (sym b) piv)
  exact .andI (full_columns_mul full ind) (.andI (integer_readout hc ht dim tests)
    (column_cap_mul (cap_metric_congr gram cap)))

theorem measured_basis (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    let r := shortRank S q c k f z B s
    let b := readoutRows S q c f z B
    let V := shortBasis S q c k f z B s
    let Y := matMul (unitReadout S q c k f z B) V b s r
    Γ ⊢[PRAAx] fullColumns Y b r ⋏ integerRect Y b r ⋏
      columnCap (identityMat b) Y b r (bound (natCode (sourceBound k f h a)) f) := by
  have basis := short_basis data
  have tests := short_simultaneous data
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,_,_,_,_,_,dim⟩
  exact measured_columns hc ht dim basis.andE₁ basis.andE₂.andE₂.andE₁ tests

#print axioms readout_at_prime
#print axioms integer_readout
#print axioms measured_columns
#print axioms measured_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
