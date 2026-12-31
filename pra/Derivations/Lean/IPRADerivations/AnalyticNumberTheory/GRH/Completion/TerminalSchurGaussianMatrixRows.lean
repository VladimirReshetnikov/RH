import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetQuadrature

/-! # The operator and radial tests at a signed node

Each fraction A/B bounds the matrix in the input metric and lies
under the radial decay at that very node. Using it as the scalar
integrand gives both tests needed for a normalized sum. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianMatrixEnergy (squaredGain eachSquaredGain squaredGain_mono)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalMetric (bounded squaredTolerance)
open RationalArgmin (rationalLE_congr reflexive)
open RationalArithmetic (multiply)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embedBody)
open RationalNonnegativePowers (fraction_multiply)
open RationalScalarDeterminantGaussianEmbedding (norm_embed)
open TerminalSchurGaussianSignedJetQuadrature (hypotheses)
open TerminalSchurGaussianSignedNodes (axisSquareBody denominator data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H D M C E m k R x y : PTm n} {F A B : PTm 2}

def tests (F A B : PTm 2) (H D M C E m k R y x : PTm n) :=
  let i : PTm (n+1) := var 0
  let z := data (Syn.shift M) i (Syn.shift (one : PTm n)) (Syn.shift C)
  let S := ap2 (sumF axisSquareBody) (Syn.shift D) z
  let Q := denominator (Syn.shift E) z*denominator (Syn.shift E) z
  let a := inst2 A i (Syn.shift x)
  let b := inst2 B i (Syn.shift x)
  Fm.all (lt i (Syn.shift (pw (two*M) D)) ⟶ le one b ⋏
    squaredGain (inst2 F i (Syn.shift y)) (Syn.shift m) (Syn.shift k)
      (multiply (Syn.shift R) (squaredTolerance a b)) ⋏
    realOrder constantF decayF (radiusPoint a b) (decayData S (Syn.shift H*Q)))

theorem rows (h : Γ ⊢[PRAAx] tests F A B H D M C E m k R y x) :
    let W := fraction A B
    let N := pw (two*M) D
    Γ ⊢[PRAAx] nonnegativeRows W N x ⋏ eachSquaredGain F W N y x m k R ⋏
      hypotheses (embedBody W) A B H D M one C E x := by
  intro W N
  have row := h.allImpOpen
  have hb := row.andE₁
  let a := inst2 A (var 0) (Syn.shift x)
  let b := inst2 B (var 0) (Syn.shift x)
  have sq := fraction_multiply a b a b hb hb
  have rad : _ ⊢[PRAAx] bounded (embed (fraction a b)) a b :=
    rationalLE_congr ((norm_embed _).eqTrans sq).eqSymm (.eqRefl _) (reflexive _)
  refine .andI (.allImpI ?_) (.andI (.allImpI ?_) (.allImpI ?_))
  · simp only [W,inst2,subst_fraction]
    exact fraction_order zero one a b (le_refl _) hb (by ipra_le!)
  · simp only [W,inst2,subst_fraction]
    exact squaredGain_mono row.andE₂.andE₁
      (rationalLE_congr (.eqRefl _) (RationalAlgebra.multiply_congr (.eqRefl _) sq.eqSymm)
        (reflexive _))
  · simp only [W,embedBody,inst2,subst_embed,subst_fraction,TerminalSchurGaussianSignedJetQuadrature.nodeBound]
    exact .andI hb (.andI rad row.andE₂.andE₂)

#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix
