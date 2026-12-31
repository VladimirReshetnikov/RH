import IPRADerivations.Foundations.FilteredInverse
import IPRADerivations.Foundations.FilteredRankBound

/-! # Counting retained rows with a separate parameter for their keys

A bounded search recovers a retained row from its key. This gives a
retraction into the whole key interval even when the filter and the
key program use different parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K key : PTm 2} {N R x u i j : PTm n}

def boundedVia (K key : PTm 2) (N R x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    lt (inst2 key (var 0) (Syn.shift u)) (Syn.shift R))

def distinctFromVia (K key : PTm 2) (N x u i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    inst2 key (Syn.shift i) (Syn.shift u) ≐ inst2 key (var 0) (Syn.shift u) ⟶
    Syn.shift i ≐ var 0)

def distinctVia (K key : PTm 2) (N x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    distinctFromVia K key (Syn.shift N) (Syn.shift x) (Syn.shift u) (var 0))

ipra_subst [boundedVia, distinctFromVia]
ipra_subst distinctVia

theorem key_lt_via (ran : Γ ⊢[PRAAx] boundedVia K key N R x u)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt (inst2 key i u) R := by
  ipra_elim ran at i with [hi,ai] using [boundedVia,subst_inst2]

theorem key_injective_via (sep : Γ ⊢[PRAAx] distinctVia K key N x u)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero))
    (e : Γ ⊢[PRAAx] inst2 key i u ≐ inst2 key j u) :
    Γ ⊢[PRAAx] i ≐ j := by
  ipra_elim sep at i with [hi,ai] using [distinctVia,subst_distinctFromVia,subst_inst2]
    at j with [hj,aj,e] using [distinctFromVia,subst_inst2]

def viaDecoder (K key : PTm 2) : PTm 2 :=
  let p := sndT (var 1)
  preimage K key (fstT (var 1)) (fstT p) (sndT p) (var 0)

theorem viaDecoder_at (K key : PTm 2) (N x u j : PTm n) :
    Γ ⊢[PRAAx] inst2 (viaDecoder K key) j (pairT N (pairT x u)) ≐ preimage K key N x u j := by
  ipra_eval! [viaDecoder,subst_preimage]

theorem key_retracts_via (ran : Γ ⊢[PRAAx] boundedVia K key N R x u)
    (sep : Γ ⊢[PRAAx] distinctVia K key N x u) :
    Γ ⊢[PRAAx] retractsVia K one key (viaDecoder K key) N R x zero u (pairT N (pairT x u)) := by
  unfold retractsVia
  ipra_enter [hi,a] with [ran,sep] using [subst_boundedVia,subst_distinctVia,subst_pairT]
  ipra_scope i sh Δ shifting [u]
  have w := preimage_spec key u' hi a
  exact .andI (key_lt_via ran hi a) (.andI (one_kept _ _)
    ((viaDecoder_at _ _ _ _ _ _).eqTrans (key_injective_via sep w.andE₁ w.andE₂.andE₁ hi a w.andE₂.andE₂)))

theorem rank_bound_via (ran : Γ ⊢[PRAAx] boundedVia K key N R x u)
    (sep : Γ ⊢[PRAAx] distinctVia K key N x u) : Γ ⊢[PRAAx] le (rank K N x) R :=
  le_trans (rank_le_via (key_retracts_via ran sep)) (rank_cap one R zero)

#print axioms key_lt_via
#print axioms key_injective_via
#print axioms viaDecoder_at
#print axioms key_retracts_via
#print axioms rank_bound_via

end LeanProofs.IPRA.Foundations.FilteredEnumeration
