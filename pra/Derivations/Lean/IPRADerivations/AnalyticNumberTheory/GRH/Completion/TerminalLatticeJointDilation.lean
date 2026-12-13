import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointTransport

/-! Separate the local charge from every power of the rational
action. The scalar at the j-th step is exactly c raised to j. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeMixed (orbit subst_orbit exactMoment subst_exactMoment)
open TerminalIndexedLattice (walk subst_walk start)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalLatticeKrylov (lifted_dilation)
open TerminalLatticeApprox (lift_canonical)
open TerminalIndexedCompanion (unit subst_unit)
open SpreadCodedMatrixAlgebra (matScale matScale_mul matScale_one matScale_congr matScale_at subst_matScale
  rightMap_scale_left rightMap_scale_right)
open RationalGaussianEmbedding (embed embed_multiply subst_embed embed_congr embed_one)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalArithmetic (multiply)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalTraceRecovery (hankel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_step (c d A X Y m : PTm n)
    (e : Γ ⊢[PRAAx] same X (matScale (embed d) Y m m) m m) :
    Γ ⊢[PRAAx] same (rightMap (lift (dilate c A m) m) X m m m)
      (matScale (embed (multiply d c)) (rightMap (lift A m) Y m m m) m m) m m := by
  refine chain (pre _ _ e) (chain (rightMap_scale_right _ _ _ _ _ _) ?_)
  have h := chain (post Y m (lifted_dilation (Γ := Γ) c A m)) (rightMap_scale_left _ _ _ _ _ _)
  ipra_rw [embed_multiply d c] using [subst_same,subst_matScale]
  exact chain (matScale_congr (.eqRefl _) h) (matScale_mul _ _ _ _ _)

theorem orbit_scale (c A m j : PTm n) :
    Γ ⊢[PRAAx] same (lift (orbit (dilate c A m) m j) m)
      (matScale (embed (power c j)) (lift (orbit A m j) m) m m) m m := by
  unfold orbit
  ipra_binduct_upto j using [subst_same,subst_walk,subst_lift,subst_matScale,subst_power,subst_embed]
  · ipra_rw [start,start,power_zero,embed_one] using [subst_same,subst_lift,subst_matScale,subst_embed]
    exact flip (matScale_one _ _ _ (lift_canonical _ _))
  · ipra_step [ih,_hj] using [subst_same,subst_walk,subst_lift,subst_matScale,subst_power,subst_embed,
      subst_dilate,subst_unit]
    ipra_scope j sh Δ shifting [c,A,m]
    ipra_rw [power_succ] using [subst_same,subst_matScale,subst_embed]
    exact chain (flip (TerminalLatticeSpan.next _ _ _ _))
      (chain (scaled_step c' _ A' _ _ m' ih)
        (matScale_congr (.eqRefl _) (TerminalLatticeSpan.next _ _ _ _)))

#print axioms scaled_step
#print axioms orbit_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
