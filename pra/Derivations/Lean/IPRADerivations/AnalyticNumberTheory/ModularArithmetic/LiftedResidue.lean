import IPRADerivations.Core.CommonLemmas

/-! # Lifting a residue from M to pM

Adding M times a displacement leaves the lower digit unchanged and adds
the displacement to the quotient before reduction modulo p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.LiftedResidue

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M : PTm n}

theorem add_multiple (x y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem (x + M*y) (p*M) ≐ rem x M + rem (quo x M + y) p * M := by
  have hm := Common.pos_of_one_le hM
  have split := (Division.div_mod_mul (x := x + M*y) hm (Common.pos_of_one_le hp)).andE₂
  have step := Division.div_mod_add_mul (x := x) (k := y) hm
  refine ((congrAp2 remF (.eqRefl _) (mul_comm p M)).eqTrans split).eqTrans ?_
  exact (congrAdd (congrMul (.eqRefl M) (rem_of_eq (M := p) step.andE₁)) step.andE₂).eqTrans
    ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))

theorem scaled (p M t v : PTm n) :
    Γ ⊢[PRAAx] rem (p*t*v) (p*M) ≐ p * rem (t*v) M :=
  (rem_of_eq (mul_assoc p t v)).eqTrans (Division.rem_scale p (t*v) M)

theorem lifted (t v j : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem ((t + j*M)*v) (p*M) ≐ rem (t*v) M + rem (quo (t*v) M + v*j) p * M := by
  have e : Γ ⊢[PRAAx] (t + j*M)*v ≐ t*v + M*(v*j) := by ipra_ring
  exact (rem_of_eq e).eqTrans (add_multiple (t*v) (v*j) hp hM)

#print axioms add_multiple
#print axioms scaled
#print axioms lifted

end LeanProofs.IPRA.AnalyticNumberTheory.LiftedResidue
