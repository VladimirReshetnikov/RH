import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.InjectionCount
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # Bounding a filtered enumeration by an injection on its active rows

A key may repeat arbitrarily on inactive rows. The two bounded
conditions exclude precisely the violations counted by the injection
bound. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open LeanProofs.IPRA.Foundations.InjectionCount

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K key : PTm 2} {N R x i j : PTm n}

def boundedKeys (K key : PTm 2) (N R x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    lt (inst2 key (var 0) (Syn.shift x)) (Syn.shift R))

def distinctFrom (K key : PTm 2) (N x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    inst2 key (Syn.shift i) (Syn.shift x) ≐ inst2 key (var 0) (Syn.shift x) ⟶
    Syn.shift i ≐ var 0)

def distinctKeys (K key : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    distinctFrom K key (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst boundedKeys [Syn.subst_shift,Syn.shift_subst]
ipra_subst distinctFrom [Syn.subst_shift,Syn.shift_subst]
ipra_subst distinctKeys [Syn.subst_shift,Syn.shift_subst,subst_distinctFrom]

theorem key_lt (ran : Γ ⊢[PRAAx] boundedKeys K key N R x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt (inst2 key i x) R := by
  ipra_elim ran at i with [hi,ai] using [boundedKeys,subst_inst2]

theorem key_injective (sep : Γ ⊢[PRAAx] distinctKeys K key N x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero))
    (eq : Γ ⊢[PRAAx] inst2 key i x ≐ inst2 key j x) :
    Γ ⊢[PRAAx] i ≐ j := by
  have row : Γ ⊢[PRAAx] distinctFrom K key N x i := by
    ipra_elim sep at i with [hi,ai] using [distinctKeys,subst_distinctFrom,subst_inst2]
  ipra_elim row at j with [hj,aj,eq] using [distinctFrom,subst_inst2]

private theorem no_violation (ran : Γ ⊢[PRAAx] boundedKeys K key N R x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] Signum.sg (inst2 K i x)*monus one (monus R (inst2 key i x)) ≐ zero := by
  ipra_rcases eq_or_ne (inst2 K i x) zero as z | a with [ran,hi]
  · ipra_rw [z,Signum.sg_zero,zero_mul] using [Signum.sg]
  have h := Common.one_le_monus_of_lt _ _ (key_lt ran hi a)
  have e := le_antisymm (Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_zero _).eqSymm h))
    (zero_le _)
  exact (congrMul (.eqRefl _) e).eqTrans (mul_zero _)

private theorem no_collision (sep : Γ ⊢[PRAAx] distinctKeys K key N x)
    (hj : Γ ⊢[PRAAx] lt j N) (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] Signum.sg (inst2 K i x)*Signum.sg (inst2 K j x)*
      eqb (inst2 key i x) (inst2 key j x) ≐ zero := by
  ipra_rcases eq_or_ne (inst2 K i x) zero as z | ai with [sep,hj,hi]
  · ipra_rw [z,Signum.sg_zero,zero_mul,zero_mul] using [Signum.sg]
  ipra_rcases eq_or_ne (inst2 K j x) zero as z | aj with [sep,hj,hi,ai]
  · ipra_rw [z,Signum.sg_zero,mul_zero,zero_mul] using [Signum.sg]
  refine (congrMul (.eqRefl _) (eqb_of_ne ?_)).eqTrans (mul_zero _)
  ipra_enter [same] with [sep,hj,hi,ai,aj]
  have eq := key_injective sep (lt_of_lt_of_le hi (le_of_lt hj)) ai hj aj same
  exact lt_irrefl j _ (lt_congr eq (.eqRefl _) hi)

theorem rank_bound (ran : Γ ⊢[PRAAx] boundedKeys K key N R x)
    (sep : Γ ⊢[PRAAx] distinctKeys K key N x) : Γ ⊢[PRAAx] le (rank K N x) R := by
  refine injection_count K key ?_ ?_
  · apply sum_zero_of_bounded
    ipra_enter [hj] with [sep] using [subst_distinctKeys]
    rw [inst2_rowCB]
    apply sum_zero_of_bounded
    ipra_enter [hi] with [sep,hj] using [subst_distinctKeys]
    rw [inst2_clB]
    ipra_rw* [fst_pair,snd_pair] using [Signum.sg,subst_inst2]
    exact no_collision sep hj hi
  · apply sum_zero_of_bounded
    ipra_enter [hi] with [ran] using [subst_boundedKeys]
    rw [inst2_vB]
    ipra_rw* [fst_pair,snd_pair] using [Signum.sg,subst_inst2]
    exact no_violation ran hi

#print axioms rank_bound

end LeanProofs.IPRA.Foundations.FilteredEnumeration
