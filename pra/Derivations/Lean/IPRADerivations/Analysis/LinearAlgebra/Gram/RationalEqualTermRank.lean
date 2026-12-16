import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualTermFlags
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRank

/-! # Equal-link vanishing for the normalized terms

The trace pairing makes a positive normalized term give invertible
test Gram matrix. Hence equal maps force full exceptional width.
The off-diagonal condition on the original terms then rules out a
positive normalized term on either side at corank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matEq)
open RationalSelectedTests (dual_bound right_inverse_of_nonzero)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O K j t τ σ T M N f c d c' d' : PTm n}

theorem priced_width (s : TracePair n) (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] (s.tested x h).valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] le one c ⟶ matEq U V b b ⟶ e ≐ x.cut.q) := by
  intro h b e sp pp left
  have reg := price.andE₁
  have value := price.andE₂.andE₁.andE₂.andE₂
  unfold regular at reg
  ipra_rcases reg as ⟨field,star,nz,int,hg,hy,metric⟩
  have bound := dual_bound field star nz int (Common.one_le_mul _ _ Common.one_le_two hf)
    hg hy metric value
  have pos := bound.andE₂.andE₂
  ipra_enter [hc,same] with [pos,sp,pp,left]
  exact x.cut.full_width sp pp left.andE₁ left.andE₂.andE₁ same
    (right_inverse_of_nonzero (pos.impE hc))

theorem equal_term_flags (s : TracePair n) (x y : Side n) (Y : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (price' : Γ ⊢[PRAAx] (s.replaceTests Y).priced y H (two*f) N c' d')
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let X := s.tested x h
    let X' := (s.replaceTests Y).tested y h
    let r := monus s.v (quo x.cut.width h)
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] X'.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] matEq U V b b ⟶ (x.cut.term ≐ zero ⋎ y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] r ≐ zero ⟶ (c ≐ zero ⋏ c' ≐ zero)) := by
  intro h b e X X' r sp pp sh ph left right eq off
  have rank := X.trace_rank hf price.andE₁.andE₁ hu hv sp pp left
  exact X.flags_of_width X' hf sp pp sh ph left right eq rank.andE₂ off
    (s.priced_width x hf price sp pp left)
    ((s.replaceTests Y).priced_width y hf price' sp pp right)

#print axioms priced_width
#print axioms equal_term_flags

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
