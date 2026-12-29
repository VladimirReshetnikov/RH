import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockShearConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalUnits

/-! # Packing the complementary coordinates of a local plane

At every positive precision the two projections still add to the
identity. Joining their columns gives a basis with inverse obtained
by stacking the two coordinate maps. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (integralRect_matAdd)
open RationalMatrixAlgebra (integralRect_identityMat integralRect_matMul)
open RationalSlicedFrame (plane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k t A m b r B C D U : PTm n}

theorem localPack_plane_partition (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U) :
    Γ ⊢[PRAAx] add (pw p t) m m
      (mul (pw p t) m b m (localPack p t m b B) (localPack p t b m C))
      (mul (pw p t) m r m (localPack p t m r D) (localPack p t r m U)) ≐ unit (pw p t) m := by
  dsimp only [plane] at f
  ipra_obtain ⟨ib,ic,id,iu,_,_,_,_,part,_⟩ := f
  have bc := integralRect_matMul _ _ _ _ _ _ hp ib ic
  have du := integralRect_matMul _ _ _ _ _ _ hp id iu
  exact ipra_chain [← add_eq _ _ _ (localPack_mul t hp ib ic) (localPack_mul t hp id iu),
    ← localPack_add t hp bc du,
    localPack_congr t hp (integralRect_matAdd _ _ _ _ _ hp bc du) (integralRect_identityMat p m hp) part,
    localPack_identity m hp ht]

theorem localPack_plane_basis_at (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t)
    (hm : Γ ⊢[PRAAx] m ≐ b+r) (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U) :
    Γ ⊢[PRAAx] basisChange (pw p t) m
      (horizontal (pw p t) m b (localPack p t m b B) (localPack p t m r D))
      (vertical (pw p t) b r m (localPack p t b m C) (localPack p t r m U)) :=
  basisChange_of_partition (le_trans hp.andE₁ (le_base_pw ht)) hm
    (localPack_lt t m b B hp) (localPack_lt t m r D hp) (localPack_plane_partition hp ht f)

theorem localPack_plane_basis (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] m ≐ b+r)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U) :
    Γ ⊢[PRAAx] basisChange p m (horizontal p m b (localPack p one m b B) (localPack p one m r D))
      (vertical p b r m (localPack p one b m C) (localPack p one r m U)) := by
  have h := localPack_plane_basis_at hp (le_refl one) hm f
  ipra_rw [Common.pw_one p] at h using [subst_basisChange,subst_horizontal,subst_vertical]
  exact h

#print axioms localPack_plane_partition
#print axioms localPack_plane_basis_at
#print axioms localPack_plane_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
