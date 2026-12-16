import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleTestEstimate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleBlockValue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmptyMiddle
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMiddleWidths


/-! # The trace factor for every possible exceptional width -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (row_det)
open RationalBlockTriangular (zeroMat)
open RationalExceptionalImage (certificate)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalSelectedTests (values forms)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P H U V N f c d R m τ M r : PTm n}

theorem one_middle (s : TracePair n) (x : Cut n)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (sz : Γ ⊢[PRAAx] s.sizes (two*f) N c d) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (values H E x.common b e x.p) (zeroMat e x.p) e x.p) →
    (Γ ⊢[PRAAx] integerRect R e x.q) →
    (Γ ⊢[PRAAx] matEq (values H E x.extra b e x.q) R e x.q) →
    (Γ ⊢[PRAAx] x.q ≐ h) →
    (Γ ⊢[PRAAx] row_det R zero h ⋎ row_det R one h) →
    (Γ ⊢[PRAAx] x.middleBound H b N f c d one (s.discriminant h) one) := by
  intro h b e E hb sh ph orth ir vals width rows
  ipra_rcases rows as top | bot with [reg,sz,hb,sh,ph,orth,ir,vals,width]
  · exact s.one_middle_at x reg sz (Order.lt_succ_of_le (zero_le one)) hb sh ph orth ir vals width top
  exact s.one_middle_at x reg sz (Order.lt_succ_of_le (le_refl one)) hb sh ph orth ir vals width bot

theorem middle (s : TracePair n) (x : Cut n)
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
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V (forms H E b e) b e m τ M f) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] integerRect R e x.q) →
    (Γ ⊢[PRAAx] matEq A R e x.q) →
    (Γ ⊢[PRAAx] x.q ≐ h*r) →
    (Γ ⊢[PRAAx] x.middleBound H b N f c d one (s.discriminant h) r) := by
  intro h b e E A hb sh ph sp pp data cert ir vals width
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have lin := (s.exact_tests hh reg sz).andE₁
  have orth := data.andE₂.andE₂.andE₂.andE₂.andE₁
  have cases := x.middle_widths sp pp data cert reg.andE₁ hu hv lin
  ipra_rcases cases as empty | single | full with
    [hh,hn,hd,reg,sz,hu,hv,hb,sh,ph,sp,pp,data,cert,ir,vals,width,lin,orth]
  · have eq : _ ⊢[PRAAx] r ≐ zero := Common.mul_cancel_eq (Common.pos_of_one_le hh)
      (width.eqSymm.eqTrans (empty.eqTrans (mul_zero h).eqSymm))
    unfold Cut.middleBound
    dsimp only
    ipra_rw [eq]
    exact x.empty_middle H b c _ hn empty
  · have eq : _ ⊢[PRAAx] r ≐ one := Common.mul_cancel_eq (Common.pos_of_one_le hh)
      (width.eqSymm.eqTrans (single.eqTrans (Common.mul_one_right h).eqSymm))
    have rows := x.single_block hh reg.andE₁ hu hv lin sp pp data cert vals single
    unfold Cut.middleBound
    dsimp only
    ipra_rw [eq]
    exact s.one_middle x reg sz hb sh ph orth ir vals single rows
  have eq : _ ⊢[PRAAx] r ≐ two := Common.mul_cancel_eq (Common.pos_of_one_le hh)
    (width.eqSymm.eqTrans (full.eqSymm.eqTrans (mul_comm two h)))
  unfold Cut.middleBound
  dsimp only
  ipra_rw [eq]
  exact s.full_middle x f hh hd reg sz hb sh ph orth full cert cert.andE₂.andE₂.andE₁

#print axioms middle

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
