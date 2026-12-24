import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.GuardedTotalization

/-! # Comparing two indices in a finite total preorder

A comparison succeeds when the program returns one. Totality on equal
indices gives reflexivity. Neither the laws nor a bound on the output
of the comparator are needed to keep the selection in range. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteMinimum

open_ipra
open GuardedTotalization (sel sel_cases sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 3} {N z i j k : PTm n}

def composeRow (c : PTm 3) (N z i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 c (Syn.shift i) (Syn.shift j) (Syn.shift z) ≐ one ⟶
    inst3 c (Syn.shift j) (var 0) (Syn.shift z) ≐ one ⟶
    inst3 c (Syn.shift i) (var 0) (Syn.shift z) ≐ one)

def row (c : PTm 3) (N z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst3 c (Syn.shift i) (var 0) (Syn.shift z) ≐ one ⋎
      inst3 c (var 0) (Syn.shift i) (Syn.shift z) ≐ one) ⋏
    composeRow c (Syn.shift N) (Syn.shift z) (Syn.shift i) (var 0))

def laws (c : PTm 3) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ row c (Syn.shift N) (Syn.shift z) (var 0))

ipra_subst composeRow [Syn.subst_shift,Syn.shift_subst,subst_inst3,one]
ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_inst3,subst_composeRow,one]
ipra_subst laws [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem laws_at (h : Γ ⊢[PRAAx] laws c N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] (inst3 c i j z ≐ one ⋎ inst3 c j i z ≐ one) ⋏ composeRow c N z i j := by
  ipra_elim h at i with [hi] using [laws,subst_row]
    at j with [hj] using [row,subst_inst3,subst_composeRow,one]

theorem reflexive (h : Γ ⊢[PRAAx] laws c N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst3 c i i z ≐ one :=
  .orE (laws_at h hi hi).andE₁ .hyp0 .hyp0

theorem transitive (h : Γ ⊢[PRAAx] laws c N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (ij : Γ ⊢[PRAAx] inst3 c i j z ≐ one) (jk : Γ ⊢[PRAAx] inst3 c j k z ≐ one) :
    Γ ⊢[PRAAx] inst3 c i k z ≐ one := by
  have r := (laws_at h hi hj).andE₂
  ipra_elim r at k with [hk,ij,jk] using [composeRow,subst_inst3,one]

def pick (c : PTm 3) (i j z : PTm n) := sel (eqb (inst3 c i j z) one) i j

ipra_subst pick [sel,subst_eqb,subst_inst3,one]

theorem pick_le (c : PTm 3) (z : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (pick c i j z) j :=
  .orE (sel_cases (a := i) (d := j) (Common.eqb_zero_or_one (inst3 c i j z) one))
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) h.wk)
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl j))

theorem pick_both (h : Γ ⊢[PRAAx] laws c N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst3 c (pick c i j z) i z ≐ one ⋏ inst3 c (pick c i j z) j z ≐ one := by
  have tot := (laws_at h hi hj).andE₁
  have ii := reflexive h hi
  have jj := reflexive h hj
  ipra_cases eq_or_ne (inst3 c i j z) one as [yes,no] with [tot,ii,jj]
  · have e := sel_one (a := i) (d := j) (eqb_of_eq yes)
    exact .andI ((congrInst3 c e (.eqRefl i) (.eqRefl z)).eqTrans ii)
      ((congrInst3 c e (.eqRefl j) (.eqRefl z)).eqTrans yes)
  · have e := sel_zero (a := i) (d := j) (eqb_of_ne no)
    exact .andI ((congrInst3 c e (.eqRefl i) (.eqRefl z)).eqTrans
      (.orE tot (.botE _ (no.wk.impE .hyp0)) .hyp0))
      ((congrInst3 c e (.eqRefl j) (.eqRefl z)).eqTrans jj)

#print axioms subst_composeRow
#print axioms subst_row
#print axioms subst_laws
#print axioms laws_at
#print axioms reflexive
#print axioms transitive
#print axioms subst_pick
#print axioms pick_le
#print axioms pick_both

end LeanProofs.IPRA.Foundations.FiniteMinimum
