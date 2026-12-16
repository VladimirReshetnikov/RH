import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHeadCoordinates

/-! # Rank of the second block of a kernel splitting

The image of the complementary columns always has a left inverse.
If all rows can be prescribed on the first kernel, its image is
square and its determinant is nonzero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIntegralProjection (selected read readMap reader_left surjective)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L W X F G b m e : PTm n}

theorem last_image (G W e b m : PTm n) :
    let c := choose G W e b m
    Γ ⊢[PRAAx] matEq (matMul (readMap (matMul G W e b m) e m)
      (matMul G c.last e b c.q) c.q e c.q) (identityMat c.q) c.q c.q := by
  let P := matMul G W e b m
  have left := reader_left (selected (Γ := Γ) P e m) (read P e m)
  exact matEq_trans (matMul_congr_right _ _ _ _
    (matEq_symm (matMul_assoc G W _ e b m _))) left

theorem full_last (inv : Γ ⊢[PRAAx] matEq (matMul L W m m m) (identityMat m) m m)
    (fx : Γ ⊢[PRAAx] matEq (matMul F X b m e) (zeroMat b e) b e)
    (gx : Γ ⊢[PRAAx] matEq (matMul G X e m e) (identityMat e) e e) :
    let c := choose F W b m m
    let d := choose G c.first e m c.p
    Γ ⊢[PRAAx] d.q ≐ e ⋏ nonzero (determinant (matMul G d.last d.q m d.q) d.q) := by
  have h := surjective (onto inv fx gx)
  intro c d
  have eq : Γ ⊢[PRAAx] d.q ≐ e := h.andE₁
  have left := last_image (Γ := Γ) G c.first e m c.p
  change Γ ⊢[PRAAx] matEq (matMul (readMap (matMul G c.first e m c.p) e c.p)
    (matMul G d.last e m d.q) d.q e d.q) (identityMat d.q) d.q d.q at left
  refine .andI eq ?_
  have swap : ∀ {A R k t : PTm n}, (Γ ⊢[PRAAx] t ≐ k) →
      (Γ ⊢[PRAAx] matEq (matMul R (matMul G A k m t) t k t) (identityMat t) t t) →
      (Γ ⊢[PRAAx] nonzero (determinant (matMul G A t m t) t)) := by
    intro A R k t w r
    ipra_rw [← w] at r using [subst_matEq,subst_matMul]
    exact RationalMetricPairing.nonzero_det_of_left_inverse _ _ _ r
  exact swap eq left

#print axioms last_image
#print axioms full_last

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted
