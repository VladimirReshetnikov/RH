import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffineChoice

/-! # Recovering an integral solution from a shear count

A positive affine count gives a concrete packed solution by bounded
search. When each shear count equals the homogeneous count, the zero
intertwiner guarantees positivity for every label in range. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect matMul)
open RationalSlicedFrame (solves soluble soluble_of_solves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q k P m t W T H R : PTm n}

theorem solves_of_shearCount_positive (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (pos : Γ ⊢[PRAAx] le one (shearCount q (pw p k) m t
      (localPack p k m m W) (localPack p k t t T) H R)) :
    let P := pw p k
    let A := localPack p k m m W
    let B := localPack p k t t T
    let z := affineChoice P m t A B (shearTarget q P m t A H R)
    Γ ⊢[PRAAx] solves p k H W T m t (matMul W (rationalLift q m t R) m m t)
      (rationalLift P m t z) := by
  unfold shearCount at pos
  have hit := affineChoice_spec pos
  exact solves_of_packed_shear H R hp hk iw it hit.andE₁ hit.andE₂

theorem soluble_of_shear_counts (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (counts : Γ ⊢[PRAAx] constantShearCounts q (pw p k) m t
      (localPack p k m m W) (localPack p k t t T) H)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) :
    Γ ⊢[PRAAx] soluble p k H W T m t (matMul W (rationalLift q m t R) m m t) := by
  have eq : Γ ⊢[PRAAx] shearCount q (pw p k) m t (localPack p k m m W) (localPack p k t t T) H R ≐
      homCount (pw p k) m t (localPack p k m m W) (localPack p k t t T) := by
    ipra_elim counts at R with [hr] using [constantShearCounts,subst_size,subst_shearCount,subst_homCount]
  have big := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have pos := le_congr (.eqRefl _) eq.eqSymm (homCount_positive _ _ _ _ big)
  exact soluble_of_solves (solves_of_shearCount_positive hp hk iw it pos)

#print axioms solves_of_shearCount_positive
#print axioms soluble_of_shear_counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
