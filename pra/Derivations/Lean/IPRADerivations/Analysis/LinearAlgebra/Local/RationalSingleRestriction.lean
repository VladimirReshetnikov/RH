import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelWitness

/-! # Constructing the kernel of one integral congruence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSingleRestriction

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (levelRestriction)
open RationalKernelTail
open RationalPivotRow (state forward backward reduction subst_state subst_forward subst_backward)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columns (W p M : PTm n) := RationalKernelTail.D (forward (state W p M p)) p
def basis (W p M : PTm n) := S (columns W p M) p
def quotient (W p M : PTm n) := R (columns W p M) p
def left (W p M : PTm n) := U (backward (state W p M p)) p

ipra_subst columns [subst_D,subst_forward,subst_state]
ipra_subst basis [subst_S,subst_columns]
ipra_subst quotient [subst_R,subst_columns]
ipra_subst left [subst_U,subst_backward,subst_state]

theorem solve {W p M : PTm n} (iw : Γ ⊢[PRAAx] integerRect W one p) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] levelRestriction M (basis W p M) p one W (quotient W p M) (left W p M) one ⋏
      integerRect (quotient W p M) one p := by
  have h := reduction iw hm
  exact .andI (witness (M := M) iw h.andE₁ h.andE₂) (integer_R (integer_D h.andE₁))

#print axioms solve

end LeanProofs.IPRA.Analysis.RationalSingleRestriction
