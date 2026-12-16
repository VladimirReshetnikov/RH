import IPRADerivations.Core.Search
import IPRADerivations.Core.Division
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.EvalTactics

/-! # Bounded lookup in a finite list

Read entries modulo G and save the first matching index modulo N.
The lookup stays in range even for a missing value. Reading back the
saved index therefore tests membership without assuming injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Listing

open_ipra
open LeanProofs.IPRA.Search (mu search_found search_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N G i s w : PTm n} {L : PTm 2}

def data (N G w : PTm n) := pairT N (pairT G w)

def load (L : PTm 2) : PTm 2 :=
  let gw := sndT (var 1)
  rem (inst2 L (var 0) (sndT gw)) (fstT gw)

def mismatch (L : PTm 2) : PTm 2 :=
  monus one (eqb (inst2 (load L) (var 0) (sndT (var 1))) (fstT (var 1)))

def save (L : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  rem (mu (mismatch L) N (pairT (var 0) (var 1))) N

def hit (L : PTm 2) (s x : PTm n) := eqb (inst2 (load L) (inst2 (save L) s x) x) s

ipra_subst data
ipra_subst hit

theorem load_at (L : PTm 2) (i N G w : PTm n) :
    Γ ⊢[PRAAx] inst2 (load L) i (data N G w) ≐ rem (inst2 L i w) G := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data N G w] (load L) ≐ _
  simp only [load,subst_ap2,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 remF (congrInst2 _ (.eqRefl _) (snd_pair N (pairT G w)).sndE)
    (snd_pair N (pairT G w)).fstE

theorem mismatch_at (L : PTm 2) (i s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mismatch L) i (pairT s x) ≐ monus one (eqb (inst2 (load L) i x) s) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s x] (mismatch L) ≐ _
  simp only [mismatch,one,PTm.subst_zero,PTm.subst_succ,PTm.subst_monus,subst_eqb,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (.eqRefl one) (Common.congrEqb
    (congrInst2 _ (.eqRefl _) (snd_pair s x)) (fst_pair s x))

theorem save_at (L : PTm 2) (s N G w : PTm n) :
    Γ ⊢[PRAAx] inst2 (save L) s (data N G w) ≐ rem (mu (mismatch L) N (pairT s (data N G w))) N := by
  ipra_eval [save,data,mu]

theorem load_lt (L : PTm 2) (i N w : PTm n) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] lt (inst2 (load L) i (data N G w)) G :=
  lt_congr (load_at _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hG)).andE₂

theorem save_lt (L : PTm 2) (s G w : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (inst2 (save L) s (data N G w)) N :=
  lt_congr (save_at _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hN)).andE₂

theorem hit_of_eq (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] inst2 (load L) i (data N G w) ≐ s) :
    Γ ⊢[PRAAx] hit L s (data N G w) ≐ one := by
  have found := search_found ((mismatch_at _ _ _ _).eqTrans (Common.eqb_compl_zero_of_eq e)) hi
  have hN := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)
  have index := (save_at L s N G w).eqTrans (Division.div_mod_of_lt hN found.andE₁).andE₂
  have test := (search_spec (f := mismatch L) N zero (pairT s (data N G w))).andE₂.andE₁.impE found.andE₁
  have value := Common.eq_of_eqb_compl_zero ((mismatch_at _ _ _ _).eqSymm.eqTrans test)
  exact eqb_of_eq ((congrInst2 _ index (.eqRefl _)).eqTrans value)

theorem hit_of_entry (L : PTm 2) (G w : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] hit L (inst2 (load L) i (data N G w)) (data N G w) ≐ one :=
  hit_of_eq hi (.eqRefl _)

#print axioms load_lt
#print axioms save_lt
#print axioms hit_of_entry

end LeanProofs.IPRA.Combinatorics.WeightedTests.Listing
