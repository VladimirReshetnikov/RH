import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Core.Tactic

/-! # Integer frequencies on a cyclic grid

A frequency f defines an additive map from residues modulo N to
residues modulo M as soon as M divides Nf. Translation by a then
changes the phase by af, independently of the initial point. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N f r : PTm n}

theorem reduce_input (t : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one M)
    (period : Γ ⊢[PRAAx] rem (N*f) M ≐ zero) :
    Γ ⊢[PRAAx] rem (t*f) M ≐ rem (rem t N*f) M := by
  have pos := Common.pos_of_one_le hm
  have e := (div_mod_at (x := t) (Common.pos_of_one_le hn)).andE₁
  have v := (div_mod_at (x := N*f) pos).andE₁.eqTrans
    ((congrAdd (.eqRefl _) period).eqTrans (add_zero _))
  have split : Γ ⊢[PRAAx] t*f ≐ M*(quo (N*f) M*quo t N)+rem t N*f := by
    refine (congrMul e (.eqRefl f)).eqTrans ?_
    have rearrange : Γ ⊢[PRAAx] (N*quo t N+rem t N)*f ≐ N*f*quo t N+rem t N*f := by ipra_ring
    exact rearrange.eqTrans ((congrAdd (congrMul v (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
  exact (congrAp2 remF split (.eqRefl M)).eqTrans (rem_add_mul pos _ _)

theorem shift (a j : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one M)
    (period : Γ ⊢[PRAAx] rem (N*f) M ≐ zero)
    (step : Γ ⊢[PRAAx] rem r M ≐ rem (a*f) M) :
    Γ ⊢[PRAAx] rem (r+j*f) M ≐ rem (rem (a+j) N*f) M := by
  have e : Γ ⊢[PRAAx] a*f+j*f ≐ (a+j)*f := by ipra_ring
  exact (rem_add_congr (Common.pos_of_one_le hm) step (.eqRefl _)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (reduce_input _ hn hm period))

#print axioms reduce_input
#print axioms shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
