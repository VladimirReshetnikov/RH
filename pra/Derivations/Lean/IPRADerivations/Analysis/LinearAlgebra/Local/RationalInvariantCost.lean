import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantGenerators
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! Read an action on a lattice from its substitution on a redundant
family. An integral section lets us compare the local cost directly to
that of the substitution, independently of the ambient operator. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (clearCost cost_integral_left cost_integral_right)
open RationalLocalOptimalCarry (clearCost_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F E W R M b k s ℓ : PTm n}
variable (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul W R k s k) (identityMat k) k k)
    (sub : Γ ⊢[PRAAx] matEq (matMul E (matMul F W b k s) b b s)
      (matMul (matMul F W b k s) M b s s) b s)
    (hp : Γ ⊢[PRAAx] prime ℓ) (iw : Γ ⊢[PRAAx] integralRect ℓ W k s)
    (ir : Γ ⊢[PRAAx] integralRect ℓ R s k)

include hf inv sub in
theorem coordinate_substitution :
    Γ ⊢[PRAAx] matEq (coordinateMap F E b k) (matMul (matMul W M k s s) R k s k) k k :=
  coordinate_of_generators hf inv (matEq_trans sub (matMul_assoc F W M b k s s))

include hf inv sub hp iw ir

theorem substitution_cost :
    Γ ⊢[PRAAx] le (clearCost ℓ (coordinateMap F E b k) k k) (clearCost ℓ M s s) := by
  have e := clearCost_congr_matEq _ _ _ _ _ hp (coordinate_substitution hf inv sub)
  exact le_congr e.eqSymm (.eqRefl _)
    (le_trans (cost_integral_right _ _ _ _ _ _ hp ir) (cost_integral_left _ _ _ _ _ _ hp iw))

theorem substitution_integral (im : Γ ⊢[PRAAx] integralRect ℓ M s s) :
    Γ ⊢[PRAAx] integralRect ℓ (coordinateMap F E b k) k k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (coordinate_substitution hf inv sub)
    (integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp iw im) ir)

#print axioms coordinate_substitution
#print axioms substitution_cost
#print axioms substitution_integral

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
