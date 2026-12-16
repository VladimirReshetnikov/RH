import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullTestBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFirstMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSecondMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestBlockVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleBlockRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBlockTest

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # One trace discriminant from a complete block of tests -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (peak)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open RationalBlockMatrices (subMat)
open RationalBlockRank (row_det row_fit)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalKernelTail (integer_submatrix)
open RationalLocalDefect (matEq_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalResidualBlock (residual subst_residual)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalSelectedTests (values column_metric value_block kills_block test_block_volume)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H h N f c d R i : PTm n}

private theorem enlarge {Δ D : PTm n} (c d : PTm n)
    (low : Γ ⊢[PRAAx] le (pw one two*Δ*denominatorOf D) (magnitude D*pw N (two*f))) :
    Γ ⊢[PRAAx] le (pw Δ one*pw (one*d) two*denominatorOf D) (magnitude D*pw (peak N f c d) two) := by
  have step := mul_le_mul_right (pw d two) low
  exact le_trans (le_congr (by ipra_pow_eq) (by ipra_pow_eq) step)
    (mul_le_mul_left _ (pw_le_pw two (maximum_right c (pw N f*d))))

theorem block_minor (s : TracePair n) (X Y p : PTm n)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (sz : Γ ⊢[PRAAx] s.sizes h N c d)
    (hi : Γ ⊢[PRAAx] lt i two) :
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    let D := disc H (residual H X Y b p h) b h
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (values H E X b e p) (zeroMat e p) e p) →
    (Γ ⊢[PRAAx] integerRect R e h) →
    (Γ ⊢[PRAAx] matEq (values H E Y b e h) R e h) →
    (Γ ⊢[PRAAx] row_det R i h) →
    (Γ ⊢[PRAAx] le (pw one two*s.discriminant h*denominatorOf D) (magnitude D*pw N h)) := by
  intro b e E D hb sh ph orth ir vals nz
  have fit := row_fit h hi
  have cols := le_congr (zero_add h).eqSymm (.eqRefl _) (le_refl (Γ := Γ) h)
  have pair := matEq_trans (value_block H E Y b e h h i fit) (matEq_subMat fit cols vals)
  have pos := reg.andE₂.andE₂.andE₁
  have gram := matEq_trans (column_metric H E b h i fit) (s.test_block reg sz hi)
  have price := test_block_volume reg.andE₂.andE₂.andE₂.andE₁ pos gram
  exact residual_minor_at hb sh ph (kills_block fit orth) (integer_submatrix fit cols ir)
    pair nz pos price

theorem one_middle_at (s : TracePair n) (x : Cut n)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (sz : Γ ⊢[PRAAx] s.sizes (two*f) N c d)
    (hi : Γ ⊢[PRAAx] lt i two) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (values H E x.common b e x.p) (zeroMat e x.p) e x.p) →
    (Γ ⊢[PRAAx] integerRect R e x.q) →
    (Γ ⊢[PRAAx] matEq (values H E x.extra b e x.q) R e x.q) →
    (Γ ⊢[PRAAx] x.q ≐ h) →
    (Γ ⊢[PRAAx] row_det R i h) →
    (Γ ⊢[PRAAx] x.middleBound H b N f c d one (s.discriminant h) one) := by
  intro h b e E hb sh ph orth ir vals width nz
  unfold Cut.middleBound Cut.middle disc
  dsimp only
  ipra_rw [width] at ir using [subst_integerRect]
  ipra_rw [width] at vals using [subst_matEq,values,subst_matMul]
  ipra_rw [width] using [subst_magnitude,subst_denominatorOf,subst_determinant,subst_metricGram,subst_residual]
  exact enlarge c d (s.block_minor x.common x.extra x.p reg sz hi hb sh ph orth ir vals nz)

#print axioms block_minor
#print axioms one_middle_at

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
