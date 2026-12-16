import IPRADerivations.Foundations.ResidueWords

/-! # Recover a list of residues from its code -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ResidueWords

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {d : PTm 2} {N x y q i : PTm n}

def agree (d : PTm 2) (N x y q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 d (var 0) (Syn.shift x)) (Syn.shift q) ≐
    rem (inst2 d (var 0) (Syn.shift y)) (Syn.shift q))

ipra_subst agree [Syn.subst_shift,Syn.shift_subst,rem]

theorem agree_of_code (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] code d N x q ≐ code d N y q) :
    Γ ⊢[PRAAx] agree d N x y q := by
  unfold agree
  ipra_enter [hi] with [hq,eq] using [subst_code,rem]
  exact same_rem hq eq hi

theorem recover (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] agree d N x y q) (hi : Γ ⊢[PRAAx] lt i N)
    (hx : Γ ⊢[PRAAx] lt (inst2 d i x) q) (hy : Γ ⊢[PRAAx] lt (inst2 d i y) q) :
    Γ ⊢[PRAAx] inst2 d i x ≐ inst2 d i y := by
  have e : Γ ⊢[PRAAx] rem (inst2 d i x) q ≐ rem (inst2 d i y) q := by
    ipra_elim eq at i with [hi] using [agree,rem]
  have pos := Common.pos_of_one_le hq
  exact (FiniteSetExponential.rem_of_lt pos hx).eqSymm.eqTrans
    (e.eqTrans (FiniteSetExponential.rem_of_lt pos hy))

#print axioms agree_of_code
#print axioms recover

end LeanProofs.IPRA.Foundations.ResidueWords
