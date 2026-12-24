import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.GuardedTotalization

/-! # Branching at an interval endpoint

The sign of N ∸ i selects the first value precisely on [0,N). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.IntervalBranch

open_ipra
open GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i N : PTm n}

def below (i N a b : PTm n) := sel (Signum.sg (monus N i)) a b

ipra_subst below [sel,Signum.sg]

theorem of_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] below i N a b ≐ a :=
  sel_one (Common.sg_of_one_le (Common.one_le_monus_of_lt i N h))

theorem of_le (a b : PTm n) (h : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] below i N a b ≐ b :=
  sel_zero ((Common.congrSg h).eqTrans Signum.sg_zero)

#print axioms subst_below
#print axioms of_lt
#print axioms of_le

end LeanProofs.IPRA.Foundations.IntervalBranch
