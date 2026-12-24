import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSeparabilityFilter
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral

/-! # Integrality at every prefix of a separability filter -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalIntegralBlocks (integerBasis subst_integerBasis integerRect subst_integerRect
  integer_regular integer_mul integer_zero integer_add)
open RationalLatticeBox (integer_column)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d A B P j m : PTm n}

theorem sandwich_integer (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d m) (ib : Γ ⊢[PRAAx] integerRect B d m)
    (ip : Γ ⊢[PRAAx] integerRect P d d) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integerRect (sandwich E d A B P j) d d :=
  integer_mul (integer_regular base (integer_column ia hj))
    (integer_mul ip (integer_regular base (integer_column ib hj)))

theorem filtered_prefix_integer (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d m) (ib : Γ ⊢[PRAAx] integerRect B d m)
    (ip : Γ ⊢[PRAAx] integerRect P d d) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] integerRect (filtered E d A B P j) d d := by
  ipra_binduct_upto j using [subst_integerRect,subst_filtered]
  · ipra_rw [filtered_zero] using [subst_integerRect]
    exact integer_zero _ _
  · ipra_step [ih,hi] with [base,ia,ib,ip,hj] using
      [subst_integerBasis,subst_integerRect,subst_filtered]
    ipra_rw [filtered_succ] using [subst_integerRect]
    exact integer_add ih (sandwich_integer base ia ib ip (lt_of_lt_of_le hi hj))

theorem filtered_integer (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d m) (ib : Γ ⊢[PRAAx] integerRect B d m)
    (ip : Γ ⊢[PRAAx] integerRect P d d) :
    Γ ⊢[PRAAx] integerRect (filtered E d A B P m) d d :=
  filtered_prefix_integer base ia ib ip (le_refl m)

#print axioms sandwich_integer
#print axioms filtered_prefix_integer
#print axioms filtered_integer

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
