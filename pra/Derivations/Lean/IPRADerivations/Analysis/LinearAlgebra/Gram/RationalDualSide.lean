import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget

/-! # A lifted side with the test estimate computed from field data

The two splittings determine the width and the integer image
certificate. On equal maps a positive term forces full width,
so the index in the test rows will apply to the selected minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H A B C D X Z L F a b m k τ M f : PTm n}
variable {U V e T N W G Y' O J' L' j t : PTm n}

theorem field_side (z : CutData n) {R K K' L'' : PTm n}
    (w : TracePair n) (hf : Γ ⊢[PRAAx] le one f)
    (cols : Γ ⊢[PRAAx] b ≐ w.v*(two*f)) (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (reg : Γ ⊢[PRAAx] w.regular H (two*f))
    (size : Γ ⊢[PRAAx] w.sizes (two*f) N z.term z.minor)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat w.E w.a w.v w.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat w.E w.a w.v w.v (two*f) V)
    (hd : Γ ⊢[PRAAx] le one z.minor) (hi : Γ ⊢[PRAAx] le one z.index)
    (scale : Γ ⊢[PRAAx] T ≐ z.index*z.weight)
    (proj : Γ ⊢[PRAAx] Cut.projection A B C D H J' (forms H (w.tests (two*f)) b e) G Y' W K' L' a b e m k j t)
    (read : Γ ⊢[PRAAx] matEq W (matAdd (matMul O (hcatMat C D b m k) j b (m+k))
      (matMul L'' (constraints A B C D (forms H (w.tests (two*f)) b e) a b e m k) j (a+e) (m+k)) j (m+k)) j (m+k))
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (ir : Γ ⊢[PRAAx] integerRect R e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul (forms H (w.tests (two*f)) b e) (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k))
    (hr : Γ ⊢[PRAAx] le (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m) (two*z.rank*f))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let s := z.computeSide H U V A C X Z L F R (w.tests (two*f)) W G Y' a b m k M e j
    (Γ ⊢[PRAAx] s.lifted P H U V J' O b j t e τ T M N f
      (hcatMat A B a m k) (hcatMat C D b m k) a (m+k) ⋏
      (le one z.term ⟶ matEq U V b b ⟶ e ≐ s.cut.q)) := by
  intro s
  let E := w.tests (two*f)
  have res := z.with_tests U V (forms H E b e) e sp pp inv ix iz hm src ir eq hr base
  have prep := res.andE₁
  have cert := res.andE₂.andE₁
  have budget := w.budget s.cut hf cols rows reg size hu hv sp pp prep cert
  refine .andI (z.side (U := U) (V := V) hd hi scale proj read sp pp inv ix iz hm src ir eq
    hr base budget.andE₁) ?_
  have pos := budget.andE₂
  ipra_enter [term,same] with [sp,pp,prep,cert,pos]
  exact (s.cut.full_test N sp pp prep cert same (pos.impE term)).andE₁

#print axioms field_side

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
