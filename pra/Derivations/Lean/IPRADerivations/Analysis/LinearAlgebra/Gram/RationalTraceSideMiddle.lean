import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSideDim
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleMiddle

/-! # The middle discriminant bound with the complementary field dimension -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalExceptionalImage (certificate)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalSelectedTests (values forms)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P H U V N f c d R m τ M p i : PTm n}

theorem side_middle (s : TracePair n) (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (sz : Γ ⊢[PRAAx] s.sizes (two*f) N c d)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    let A := values H E x.extra b e x.q
    let q := monus (monus s.v i) p
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V (forms H E b e) b e m τ M f) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] integerRect R e x.q) →
    (Γ ⊢[PRAAx] matEq A R e x.q) →
    (Γ ⊢[PRAAx] x.p ≐ h*p) → (Γ ⊢[PRAAx] m ≐ h*i) →
    (Γ ⊢[PRAAx] s.v ≐ p+q+i ⋏ x.middleBound H b N f c d one (s.discriminant h) q) := by
  intro h b e E A q hb sh ph sp pp data cert ir vals psize rank
  have dim := x.trace_dimensions (Common.one_le_mul _ _ Common.one_le_two hf) psize data.andE₁ rank
  exact .andI dim.andE₂ (s.middle x hf hn hd reg sz hu hv hb sh ph sp pp data cert ir vals dim.andE₁)

#print axioms side_middle

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
