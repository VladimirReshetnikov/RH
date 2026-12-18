import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame

/-! # Read a regular span's orbit in the ambient permutation coordinates

The selected basis intertwines the two actions and induces the metric.
Consequently it suffices to estimate the original list of functions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIdentityMetric (sym pivots)
open RationalInvariantSubspace (intertwine data subst_data action eval_action selected_image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restriction_intertwines {U : PTm 2} {J L E N m r z : PTm n}
    (split : Γ ⊢[PRAAx] matEq (matMul J L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E J m m r) J m r)
    (comm : Γ ⊢[PRAAx] preserves U E N m z) :
    Γ ⊢[PRAAx] intertwines (action U) U J N m r (data J L m r z) z := by
  unfold intertwines
  ipra_enter [hg] with [split,fixed,comm] using [subst_matEq,subst_matMul,subst_data,
    subst_inst2,subst_preserves]
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  exact intertwine split fixed (preserves_at comm hg)

namespace Regular.Span

variable (a : Span n) {A B H s v b : PTm n}

theorem basis_intertwines (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] intertwines actions columnActions a.basis a.N a.rows a.target
      a.actionCode a.columnActionCode := by
  have image := selected_image _ a.table a.rows a.cols (sym (Γ := Γ) a.rows) (pivots a.rows)
  exact restriction_intertwines image.andE₂.andE₂.andE₁ image.andE₂.andE₂.andE₂
    (preserves_span a.K a.m a.k a.d a.f a.z hq hp)

theorem singleBound_of_columns (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hs : Γ ⊢[PRAAx] symmetric H s) (piv : Γ ⊢[PRAAx] positivePivots H s)
    (cols : Γ ⊢[PRAAx] matEq (matMul a.basis A a.rows a.target s) B a.rows s)
    (bound : Γ ⊢[PRAAx] singleBound columnActions (identityMat a.rows) H B a.N a.rows s v b
      a.columnActionCode) :
    Γ ⊢[PRAAx] singleBound actions a.metric H A a.N a.target s v b a.actionCode := by
  ipra_rcases a.laws hq hp as ⟨_,gs,gp,_⟩
  exact singleBound_of_embedding (sym a.rows) (pivots a.rows) gs gp hs piv
    (matEq_refl _ _ _) cols (a.basis_intertwines hq hp) bound

#print axioms basis_intertwines
#print axioms singleBound_of_columns

end Regular.Span

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
