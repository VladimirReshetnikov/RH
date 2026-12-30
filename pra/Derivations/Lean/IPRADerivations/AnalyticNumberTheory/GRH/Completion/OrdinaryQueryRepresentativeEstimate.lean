import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAssemblyEstimate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorClassTables

/-! # The real comparison with one representative per term

The norm calculation and the test of the common coefficient
matrix refer to the same reference operator. A bound g on the
stabilizer orders enters its logarithmic estimate once per
column. The length of the list still enters twice. -/

set_option autoImplicit false
set_option maxHeartbeats 6490000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalSyntheticBounds (natCode)
open OrdinaryInvolutionQueryRule (Request)
open RationalArithmetic (multiply)
open RationalClassMetric (blocks blocks_symmetric blocks_positive)
open RationalDivision (positive positive_nonzero)
open RationalFullRankSolver (fullColumns)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights)
open RationalIndependentColumns (columnCap)
open RationalLiftCompression (pairing multiplier)
open RationalLogarithmRate (under under_multiply)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrderLaws (positive_mul)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalRowProducts (assembly separated pieceBounds coefficients realify_tuple_metric
  twisted_nonzero under_count)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalTensorColumn (tuple)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e : PTm 1)

theorem reference_estimate
    {G V m s c b Y Z X R C N t x D g z p d u L a f P : PTm 1}
    {o h w E Q F S : PTm 2} {α β δ φ γ : ZT 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (orders : Γ ⊢[PRAAx] positiveWeights o s z)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric (realify Y Z b b) (b*two))
    (hp : Γ ⊢[PRAAx] positivePivots (realify Y Z b b) (b*two))
    (hc : Γ ⊢[PRAAx] positive C) (ht : Γ ⊢[PRAAx] positive t)
    (tables : Γ ⊢[PRAAx] separated h w E Q F S (c*b) (s*m) x (blocks o G s m z)
      V (e*v) p d u L a f P ⋏ pieceBounds h w E ((c*b)*two) (s*m) x N (blocks o G s m z)
        (realify (tuple Y c b) (tuple Z c b) (c*b) (c*b)) (multiply (natCode g) t))
    (rank : Γ ⊢[PRAAx] fullColumns (matMul (coefficients (tuple Y c b) (tuple Z c b) P S
      (c*b) p d u) L ((c*b)*two) d (e*v)) ((c*b)*two) (e*v))
    (hx : Γ ⊢[PRAAx] fullColumns X (e*v) (e*r))
    (short : Γ ⊢[PRAAx] columnCap (blocks o G s m z) (matMul V X (s*m) (e*v) (e*r))
      (s*m) (e*r) (ratio (shortCapNum q) (shortCapDen q)))
    (aux : Γ ⊢[PRAAx] columnCap (blocks o G s m z) V (s*m) (e*v)
      (ratio (auxiliaryNum q) (auxiliaryDen q)))
    (hd : Γ ⊢[PRAAx] le one D)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf C)) (denominatorOf C) D α)
    (count : Γ ⊢[PRAAx] under N one D β)
    (group : Γ ⊢[PRAAx] under g one D δ)
    (piece : Γ ⊢[PRAAx] under (zabs (numeratorOf t)) (denominatorOf t) D φ)
    (correction : Γ ⊢[PRAAx] under (zabs (numeratorOf R)) (denominatorOf R) D γ)
    (fit : Γ ⊢[PRAAx] zle
      (ZT.ofNat (liftScale q)*(ZT.ofNat (e*v)*(α + (β+β+(δ+φ)) + γ)) +
        ZT.ofNat D*(liftOrder q v e+ZT.ofNat one)) (ZT.ofNat zero)) :
    let k := e*v
    let A := blocks o G s m z
    let H := realify (tuple Y c b) (tuple Z c b) (c*b) (c*b)
    let U := assembly C A H h w E ((c*b)*two) (s*m) x
    Γ ⊢[PRAAx] nonzero (determinant (pairing A V U (s*m) k) k) ⋏ nonzero R ⋏
      shortBasisBounds q r v e (metricGram A V (s*m) k) X (multiplier A V U (s*m) k R) := by
  intro k A H U
  have sym := blocks_symmetric o s z gs
  have pos := blocks_positive orders gs gp
  have metric := realify_tuple_metric c hs hp
  have nz := twisted_nonzero sym metric.andE₁ metric.andE₂ (positive_nonzero hc) tables.andE₁ rank
  have cost := under_multiply hd (under_count group) piece
  have ok := positive_mul (positive_natCode_of_pos group.andE₁.andE₁) ht
  exact .andI nz (.andI correction.andE₁.andE₁
    (short_basis_of_assembly q r v e guard sym pos metric.andE₁ metric.andE₂ hc ok
      tables.andE₂ nz hx short aux hd scalar count cost correction fit))

#print axioms reference_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
