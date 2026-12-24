import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorColumn

/-! # Generators in a tensor basis

The combined index names the exact Kronecker product. Regularity
also holds for arbitrary regular factors, including an identity
matrix for which no basis index has been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq)
open RationalMatrixAlgebra (matEq_trans matEq_symm matEq_of_eq)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg inRegAlg_congr_matEq inRegAlg_regRep algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b u h k i j U V : PTm n}

theorem tensorBasis_pair (E F : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (i*k+j) (h*k) ⋏
      entry (tensorBasis E F h k) (i*k+j) ≐ matKron (entry E i) (entry F j) h h k k := by
  have range := Order.mul_add_lt_mul hi hj
  have hk := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  have qr := div_mod_unique_at hk (congrAdd (mul_comm i k) (.eqRefl j)) hj
  refine .andI range ((tensorBasis_at E F range).eqTrans ?_)
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_matKron,subst_entry]

theorem tensor_entry_regular (alg : Γ ⊢[PRAAx] isRatAlg (tensorBasis E F h k) u (h*k))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) u (h*k) (matKron (entry E i) (entry F j) h h k k) := by
  have pair := tensorBasis_pair E F hi hj
  exact inRegAlg_congr_matEq (matEq_of_eq pair.andE₂) (regular_entry alg pair.andE₁)

theorem tensor_generator_regular (pos : Γ ⊢[PRAAx] le one (h*k))
    (alg : Γ ⊢[PRAAx] isRatAlg (tensorBasis E F h k) u (h*k))
    (ru : Γ ⊢[PRAAx] inRegAlg E a h U) (rv : Γ ⊢[PRAAx] inRegAlg F b k V) :
    Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) u (h*k) (matKron U V h h k k) := by
  have eq := matEq_trans (tensor_action E F (algCoords U a h) (algCoords V b k) pos)
    (matKron_congr_matEq (matEq_symm ru) (matEq_symm rv))
  exact inRegAlg_congr_matEq eq (inRegAlg_regRep _ _ _ _ alg)

#print axioms tensorBasis_pair
#print axioms tensor_entry_regular
#print axioms tensor_generator_regular

end LeanProofs.IPRA.Analysis.RationalMetricGraph
