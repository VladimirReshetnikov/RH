import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTailQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedAtRank

/-! # The discriminant divisor of the divided tail pairing

In power coordinates the same field scalar changes both trace
forms to coefficient forms. Its determinant on the image of the
difference supplies one discriminant per field dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (selectedRank)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalMetricGraph (powerBasis power_factor integer_traceForm topForm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg traceForm basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h k u v i P₀ H U V G₀ A B R S L T r : PTm n}
variable {J O j t e τ σ M N f F F' Q m K : PTm n}

theorem trace_quotient (x y : Side n) (w : Frame n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a k k h P₀)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G₀)
    (ig : Γ ⊢[PRAAx] integerMatrix G₀ (u*h))
    (dim : Γ ⊢[PRAAx] m ≐ h*i)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a k u h B)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a u u h w.move)
    (hs : Γ ⊢[PRAAx] isBlockAlgMat E a v u h S)
    (hm : Γ ⊢[PRAAx] le one M) :
    let b := k*h
    let d := u*h
    let s := v*h
    let Y := basisTraceGram E C h
    let Δ := magnitude (determinant Y h)
    let P := traceForm Y P₀ k h
    let G := traceForm Y G₀ u h
    let Z := quotient M (pairingDifference P H U V x.cut.last y.cut.last b m) m
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] w.valid y x Q F' F j t d M τ) →
    (Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) →
    (Γ ⊢[PRAAx] x.lifted P H U V J O b j t e τ T M N f R A r d) →
    (Γ ⊢[PRAAx] y.lifted P H U V J O b j t e σ T M N f S B s d) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L K d b r s) →
    (Γ ⊢[PRAAx] integerMatrix Z m ⋏ (nonzero (determinant Z m) ⟶
      le (pw Δ i) (magnitude (determinant Z m)))) := by
  intro b d s Y Δ P G Z sp pp iso back rank left right link
  have p := power_factor star ic basis pow hh hp
  have g := power_factor star ic basis pow hh hg
  have hw := p.andE₂.andE₁
  have size := p.andE₂.andE₂.andE₁
  have raw := tail_quotient x y w hm (integer_traceForm (integer_basis_trace star ic basis) ig)
    back rank left right link
  have reduced := scalar_quotient x y w field hw nz size hu hv hb hk hs hm iso
    p.andE₂.andE₂.andE₂ g.andE₂.andE₂.andE₂ (integer_traceForm g.andE₁ ig)
    back rank left right link
  have data := y.cut.prepared_at_rank right.andE₁.andE₁ rank
  have val := y.cut.tail_power x.cut.last field hh hu hv hw size dim sp pp iso
    p.andE₂.andE₂.andE₂ data raw reduced
  refine .andI raw (.impI ?_)
  have positive := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) val.wk .hyp0)
  exact le_congr (one_mul _) val.wk.eqSymm (mul_le_mul_right _ positive)

#print axioms trace_quotient

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
