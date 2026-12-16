import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointPower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointCuts

/-! # The normalized joint discriminant of two projected cuts

On the same joint columns substitute the leading coefficient form
for the trace metric. The resulting positive integer removes exactly
one absolute trace discriminant per common field dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count)
open RationalCommonIndex (transport_back)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageIntersection (joint_power joint_integral)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMetricGraph (powerBasis topForm integer_traceForm)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (isStarAlg traceForm basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h G u k w H P U V O K τ σ M N f t T : PTm n}

theorem pair_power (x y : Side n) (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (ho : Γ ⊢[PRAAx] isBlockAlgMat E a u k h O)
    (rows : Γ ⊢[PRAAx] isBlockAlgMat E a w k h (forms H x.tests (k*h) (w*h)))
    (hm : Γ ⊢[PRAAx] le one M) :
    let b := k*h
    let j := u*h
    let e := w*h
    let F := basisTraceGram E C h
    let J := traceForm F G u h
    let d := magnitude (determinant F h)
    let r := count (x.fieldMap H U V O k w h u) u k h
    let D := x.value y J j t M
    let Z := x.value y (traceForm (topForm E C h) G u h) j t M
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric J j) → (Γ ⊢[PRAAx] positivePivots J j) →
    (Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] x.compatible y H U V K b e) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*r ⋏ D ≐ Z * pw d r ⋏ le one Z ⋏ le (pw d r) D) := by
  intro b j e F J d r D Z sp pp sh ph sj pj left right eq
  have span := x.cut.projected_span y.cut sp pp left.andE₁ right.andE₁ left.andE₂.andE₁
    right.andE₂.andE₁ eq left.andE₂.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₂.andE₁
  have hx := left.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂
  have hy := transport_back span.andE₂.andE₂ right.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂
  have lx := x.independent sh ph left
  have ij := integer_traceForm (integer_basis_trace star ic basis) ig
  have int := joint_integral ij sj pj lx hm hx hy
  ipra_rcases x.common_field field hu hv ho rows sp pp left as ⟨ha,av,va⟩
  exact joint_power field star ic basis pow hh hg ig ha av va lx hm hx hy int.andE₁

#print axioms pair_power

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
