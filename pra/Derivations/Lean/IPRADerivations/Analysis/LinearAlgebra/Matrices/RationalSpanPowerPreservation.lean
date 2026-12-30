import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwiningAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceSymmetrization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformReader

/-! # Equivariance of the ambient power products

An isometric action commutes with the adjoint of every operator it
commutes with. Symmetrize on the selected span, extend by zero, then
take the two powers on the full space of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalCyclicAction (commute_add power)
open RationalIndependentColumns (isometries isometry_at subst_isometries)
open RationalMatrixAlgebra (matEq_symm matMul)
open RationalMetricTraceInequalities (adjointSum subst_adjointSum intertwining_adjoint powerTest)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {G K T N m y : PTm n}

theorem preserves_adjointSum (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] preserves U K N m y) :
    Γ ⊢[PRAAx] preserves U (adjointSum G K m) N m y := by
  unfold preserves
  ipra_enter [hi] with [gs,gp,iso,h] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_preserves,subst_adjointSum]
  have nz := symmetric_positive_nonzero _ _ gs gp
  have u := isometry_at iso hi
  have k := matEq_symm (preserves_at h hi)
  exact matEq_symm (commute_add k (matEq_symm (intertwining_adjoint nz nz u u k)))

theorem preserves_powerTest (i : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] preserves U K N m y) :
    Γ ⊢[PRAAx] preserves U (powerTest G K m i) N m y :=
  preserves_adjointSum gs gp iso (preserves_power i h)

namespace Regular.Span

open RationalIdentityMetric (sym pivots)
open RationalInvariantSubspace (extension preserves_extension selected_image)

variable (a : Span n)

theorem preserves_ambient (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (h : Γ ⊢[PRAAx] preserves actions K a.N a.target a.actionCode) :
    Γ ⊢[PRAAx] preserves columnActions (extension a.basis a.reader K a.rows a.target)
      a.N a.rows a.columnActionCode := by
  have img := selected_image _ a.table a.rows a.cols (sym (Γ := Γ) a.rows) (pivots a.rows)
  exact preserves_extension img.andE₂.andE₂.andE₁ img.andE₂.andE₂.andE₂ a.reader_left
    (preserves_span a.K a.m a.k a.d a.f a.z hq hp) h

theorem preserves_generatorProduct (n0 u w : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (pk : Γ ⊢[PRAAx] preserves actions K a.N a.target a.actionCode)
    (pt : Γ ⊢[PRAAx] preserves actions T a.N a.target a.actionCode) :
    Γ ⊢[PRAAx] preserves columnActions
      (matMul (power (extension a.basis a.reader (powerTest a.metric K a.target n0)
        a.rows a.target) a.rows u)
        (power (extension a.basis a.reader T a.rows a.target) a.rows (succ w))
        a.rows a.rows a.rows) a.N a.rows a.columnActionCode := by
  ipra_obtain ⟨_,gs,gp,iso,_⟩ := a.laws hq hp
  have test := preserves_powerTest n0 gs gp iso pk
  exact preserves_product (preserves_power u (a.preserves_ambient hq hp test))
    (preserves_power (succ w) (a.preserves_ambient hq hp pt))

#print axioms preserves_adjointSum
#print axioms preserves_powerTest
#print axioms preserves_ambient
#print axioms preserves_generatorProduct

end Regular.Span

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
