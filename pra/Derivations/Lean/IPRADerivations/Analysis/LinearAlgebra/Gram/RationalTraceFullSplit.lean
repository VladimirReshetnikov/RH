import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCutBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmptyTail

/-! # The trace bound for a full exceptional pair with empty complement -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalExceptionalImage (certificate minor)
open RationalMatrixAlgebra (matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (values)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H N f c d R z p m D' D I τ T M : PTm n}

theorem full_split (s : TracePair n) (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one d)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (sz : Γ ⊢[PRAAx] s.sizes (two*f) N c d) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    let A := values H E x.extra b e x.q
    let Δ := s.discriminant h
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (values H E x.common b e x.p) (zeroMat e x.p) e x.p) →
    (Γ ⊢[PRAAx] e ≐ x.q) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] le z (magnitude (determinant (minor A R e x.q) x.q))) →
    (Γ ⊢[PRAAx] x.p ≐ h*p) → (Γ ⊢[PRAAx] b ≐ x.width+m) → (Γ ⊢[PRAAx] m ≐ zero) →
    (Γ ⊢[PRAAx] x.estimates H b m D' I τ T M N f one) →
    (Γ ⊢[PRAAx] D' ≐ D*pw Δ p) →
    (Γ ⊢[PRAAx] le (pw x.minor two) (pw Δ s.v*pw d two)) →
    (Γ ⊢[PRAAx] commonBound D (x.traceGauge M N f c d) T z I τ) := by
  intro h b e E A Δ hb sh ph orth full cert low psize size empty est power cap
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have dim : Γ ⊢[PRAAx] s.v ≐ p+two+zero := by
    apply Common.mul_cancel_eq (Common.pos_of_one_le hh)
    exact (mul_comm h s.v).eqTrans (size.eqTrans
      ((congrAdd (congrAdd psize full.eqSymm) empty).eqTrans (by unfold e h; ipra_ring)))
  have middle := s.full_middle x f hh hd reg sz hb sh ph orth full cert low
  have pos : Γ ⊢[PRAAx] le one Δ := reg.andE₂.andE₂.andE₁
  unfold Cut.estimates at est
  dsimp only at est
  ipra_rcases est as ⟨_,hi,scale,inv,hc,_,hz⟩
  have bound := x.trace_bounds sh ph hd hi scale pos dim inv
    (le_congr (congrMul power (.eqRefl _)) (.eqRefl _) hc) middle hz cap
  have out := empty_tail (H := H) (X := x.tail H b m) (b := b) bound.andE₁ empty
  ipra_rw [pw_zero Δ,one_mul] at out using [subst_commonBound]
  exact out

#print axioms full_split

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
