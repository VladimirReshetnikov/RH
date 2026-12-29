import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualRankImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankTransport
import IPRADerivations.Core.Chain

/-! # Inverting a map on an invariant subspace

A left inverse of X gives XP the same rank as P. If P fixes XP, the
columns of XP therefore span the image of P. For an idempotent P this
lets us pull membership in that image back along X. A nonzero kernel
on the quotient thus detects singularity of X on the full space. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalInvariantRestriction

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image sectionMap)
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X L V Z m k : PTm n}

theorem solve_on_image
    (inv : Γ ⊢[PRAAx] matEq (matMul L X m m m) (identityMat m) m m)
    (stable : Γ ⊢[PRAAx] matEq (matMul P (matMul X P m m m) m m m) (matMul X P m m m) m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul P Z m m k) Z m k) :
    let Y := matMul X P m m m
    let S := sectionMap (identityMat m) Y m m
    Γ ⊢[PRAAx] matEq (matMul Y (matMul S Z m m k) m m k) Z m k := by
  let Y := matMul X P m m m
  have gs := sym (Γ := Γ) m
  have gp := pivots (Γ := Γ) m
  have rank := rank_of_left_inverse P m gs gp gs gp inv
  have proj := (image P m gs gp).andE₂.andE₂
  have incl := fixes_equal stable (fixes_right_mul Y m proj)
  have back := fixes_of_equal_rank gs gp incl rank
  exact matEq_trans (matMul_replace_left Z k (image Y m gs gp).andE₂.andE₁)
    (fixes_equal fixed (fixes_right_mul Z k back))

theorem fixed_of_left_inverse
    (inv : Γ ⊢[PRAAx] matEq (matMul L X m m m) (identityMat m) m m)
    (idem : Γ ⊢[PRAAx] idempotent P m)
    (stable : Γ ⊢[PRAAx] matEq (matMul P (matMul X P m m m) m m m) (matMul X P m m m) m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul P (matMul X V m m k) m m k) (matMul X V m m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul P V m m k) V m k := by
  let S := sectionMap (identityMat m) (matMul X P m m m) m m
  let W := matMul S (matMul X V m m k) m m k
  have pre : Γ ⊢[PRAAx] matEq (matMul P W m m k) V m k :=
    ipra_chain matEq_trans [matEq_symm (matMul_replace_left W k (matMul_inverse_pair_left P m inv)),
      matMul_congr_right L m m k (solve_on_image inv stable fixed),matMul_inverse_pair_left V k inv]
  exact fixes_equal pre (fixes_right_mul W k idem)

theorem singular_of_quotient_kernel
    (idem : Γ ⊢[PRAAx] idempotent P m)
    (stable : Γ ⊢[PRAAx] matEq (matMul P (matMul X P m m m) m m m) (matMul X P m m m) m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul P (matMul X V m m k) m m k) (matMul X V m m k) m k)
    (outside : Γ ⊢[PRAAx] neg (matEq (matMul P V m m k) V m k)) :
    Γ ⊢[PRAAx] neg (nonzero (determinant X m)) := by
  ipra_enter [nz] with [idem,stable,fixed,outside]
  exact outside.impE (fixed_of_left_inverse (ratInv_mul_left X m nz) idem stable fixed)

#print axioms solve_on_image
#print axioms fixed_of_left_inverse
#print axioms singular_of_quotient_kernel

end LeanProofs.IPRA.Analysis.RationalInvariantRestriction
