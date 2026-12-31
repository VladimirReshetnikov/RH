import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIsometryInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Agreement on a regular factor gives a row stabilizer

Left multiplication by the inverse preserves the given precision. The
inverse commutes with the regular scalar, which need not be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (reg_commute)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt fixesRows leftAt congrAt)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalStarAlgebraTraceForm (inRegAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E a C m h Q V S : PTm n}

theorem local_isometry_inv (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lv : Γ ⊢[PRAAx] localIsometry p E a C m h V) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (ratInv V (m*h)) :=
  .andI (isometry_inv b.andE₂.andE₁.andE₁ lv.andE₁)
    (integral_isometry_inverse hp b lv.andE₁ lv.andE₂)

theorem factor_stabilizer (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (lv : Γ ⊢[PRAAx] localIsometry p E a C m h V)
    (ls : Γ ⊢[PRAAx] localIsometry p E a C m h S)
    (agree : Γ ⊢[PRAAx] modAt p k (matMul (blockMetric Q m h) S (m*h) (m*h) (m*h))
      (matMul (blockMetric Q m h) V (m*h) (m*h) (m*h)) (m*h) (m*h)) :
    let d := m*h
    let T := matMul (ratInv V d) S d d d
    Γ ⊢[PRAAx] localIsometry p E a C m h T ⋏ fixesRows p k (blockMetric Q m h) d T d := by
  let d := m*h
  let F := blockMetric Q m h
  have li := local_isometry_inv hp b lv
  have comm := reg_commute b.andE₂.andE₁.andE₁ iq li.andE₁.andE₁.andE₁
  have inv := ratInv_mul_left V d lv.andE₁.andE₁.andE₂
  exact .andI (local_isometry_mul hp b li ls)
    (congrAt hp (leftAt hp li.andE₂ agree)
      (matEq_trans (matMul_replace_left S d comm) (matMul_assoc _ F S d d d d))
      (matEq_trans (matMul_replace_left V d (matEq_symm comm)) (matMul_inverse_pair_right F d inv)))

#print axioms local_isometry_inv
#print axioms factor_stabilizer

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
