import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BinderTactics

/-! # Finite words of residues

Reduce each digit before packing. Equal codes then give congruence
at every coordinate, and exact equality for digits below the radix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ResidueWords

open_ipra
open ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residue (d : PTm 2) : PTm 2 :=
  rem (inst2 d (var 0) (fstT (var 1))) (sndT (var 1))

def code (d : PTm 2) (N x q : PTm n) := packed (residue d) N (pairT x q) q

ipra_subst code [subst_packed]

theorem residue_at (d : PTm 2) (i x q : PTm n) :
    Γ ⊢[PRAAx] inst2 (residue d) i (pairT x q) ≐ rem (inst2 d i x) q := by
  ipra_eval [residue,rem]
  exact congrAp2 remF (congrInst2 d (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

private theorem digits (d : PTm 2) (N x : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 (residue d) (var 0) (Syn.shift (pairT x q))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  ipra_rw [residue_at]
  exact (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem code_lt (d : PTm 2) (N x : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (code d N x q) (pw q N) :=
  packed_lt _ _ _ _ (digits d N x hq)

theorem code_digit (d : PTm 2) (x : PTm n) {N q i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (quo (code d N x q) (pw q i)) q ≐ rem (inst2 d i x) q :=
  (packed_digit _ _ _ _ _ (digits d N x hq) hi).eqTrans (residue_at _ _ _ _)

variable {d : PTm 2} {N x y q i : PTm n}

theorem same_rem (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] code d N x q ≐ code d N y q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (inst2 d i x) q ≐ rem (inst2 d i y) q :=
  (code_digit d x hq hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)).eqTrans (code_digit d y hq hi))

theorem same_digit (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] code d N x q ≐ code d N y q) (hi : Γ ⊢[PRAAx] lt i N)
    (hx : Γ ⊢[PRAAx] lt (inst2 d i x) q) (hy : Γ ⊢[PRAAx] lt (inst2 d i y) q) :
    Γ ⊢[PRAAx] inst2 d i x ≐ inst2 d i y := by
  have pos := Common.pos_of_one_le hq
  exact (rem_of_lt pos hx).eqSymm.eqTrans ((same_rem hq eq hi).eqTrans (rem_of_lt pos hy))

#print axioms code_lt
#print axioms code_digit
#print axioms same_rem
#print axioms same_digit

end LeanProofs.IPRA.Foundations.ResidueWords
