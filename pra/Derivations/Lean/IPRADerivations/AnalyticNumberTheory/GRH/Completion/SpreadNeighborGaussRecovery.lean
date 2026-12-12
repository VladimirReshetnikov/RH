import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAnchor

/-! A code injective on the radical suffices. The decoder searches
the original q^d words for a stationary word with that code. A final
remainder keeps the output in the box even for unused codes. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open SpreadNeighborAnchor (search test test_at subst_search)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def unique (A : System) (U : PTm 2) (h x : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶
    A.radical (var 0) (Syn.shift x) ⟶
    (inst2 U (var 0) (Syn.shift x) ≐ inst2 U (Syn.shift h) (Syn.shift x)) ⟶
    (var 0 ≐ Syn.shift h))

def separates (A : System) (U : PTm 2) (B x : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶
    A.radical (var 0) (Syn.shift x) ⟶
    (lt (inst2 U (var 0) (Syn.shift x)) (Syn.shift B) ⋏ A.unique U (var 0) (Syn.shift x)))

def key (A : System) (U : PTm 2) : PTm 2 :=
  pairT (inst2 A.flag (var 0) (var 1)) (inst2 U (var 0) (var 1))

def decoder (A : System) (U : PTm 2) : PTm 2 :=
  rem (search (A.key U) (A.size (var 1)) (var 1) (pairT one (var 0))) (A.size (var 1))

ipra_subst unique [subst_size,subst_radical,Syn.subst_shift,Syn.shift_subst]
ipra_subst separates [subst_size,subst_radical,subst_unique,Syn.subst_shift,Syn.shift_subst]

theorem key_at (A : System) (U : PTm 2) (h x : PTm n) :
    inst2 (A.key U) h x = pairT (inst2 A.flag h x) (inst2 U h x) := by
  change Syn.subst ![h,x] (A.key U) = _
  simp only [key,subst_pairT,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem decoder_at (A : System) (U : PTm 2) (j x : PTm n) :
    inst2 (A.decoder U) j x = rem (search (A.key U) (A.size x) x (pairT one j)) (A.size x) := by
  change Syn.subst ![j,x] (A.decoder U) = _
  simp only [decoder,subst_ap2,subst_search,subst_size,subst_pairT,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem recover (A : System) (U : PTm 2) (h x : PTm n) (hn : Γ ⊢[PRAAx] le two (A.size x))
    (hh : Γ ⊢[PRAAx] lt h (A.size x)) (active : Γ ⊢[PRAAx] inst2 A.flag h x ≐ one)
    (un : Γ ⊢[PRAAx] A.unique U h x) :
    Γ ⊢[PRAAx] inst2 (A.decoder U) (inst2 U h x) x ≐ h := by
  let y := pairT one (inst2 U h x)
  let k := search (A.key U) (A.size x) x y
  have eq : Γ ⊢[PRAAx] inst2 (A.key U) h x ≐ y := by
    rw [key_at]
    exact congrPairT active (.eqRefl _)
  have z := ((test_at (A.key U) h x y).eqTrans
    (congrMonus (.eqRefl one) (eqb_of_eq eq))).eqTrans (monus_self _)
  have s := Search.search_found (f := test (A.key U)) z hh
  have hk : Γ ⊢[PRAAx] lt k (A.size x) := s.andE₁
  have e : Γ ⊢[PRAAx] inst2 (A.key U) k x ≐ y :=
    Common.eq_of_eqb_compl_zero ((test_at _ _ _ _).eqSymm.eqTrans s.andE₂.andE₁)
  rw [key_at] at e
  have found := A.stationary_word k x ((fst_pair _ _).eqSymm.eqTrans
    ((congrFst e).eqTrans (fst_pair _ _)))
  have same := (snd_pair _ _).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair _ _))
  rw [decoder_at]
  refine (Euler.rem_small hn hk).eqTrans ?_
  ipra_elim un at k with [hk,found,same] using [unique,subst_size,subst_radical]

theorem covers_of_separation (A : System) (U : PTm 2) (B x : PTm n)
    (hn : Γ ⊢[PRAAx] le two (A.size x))
    (s : Γ ⊢[PRAAx] A.separates U B x) :
    Γ ⊢[PRAAx] covers A.flag U (A.decoder U) (A.size x) B x := by
  unfold covers
  refine .andI ?_ ?_
  · ipra_enter [_hi] with [hn] using [subst_size]
    rw [decoder_at]
    exact (div_mod_at (Common.pos_of_two_le hn)).andE₂
  ipra_enter [hi] with [hn] using [subst_size]
  have a := s.allOpen.wk.impE hi
  ipra_rcases A.flag_cases (var 0) (Syn.shift x) as z | act with [a,hi,hn]
  · exact .orI₁ z
  · have b := a.impE (A.stationary_word _ _ act)
    exact .orI₂ (.andI (le_congr act.eqSymm (.eqRefl _) (le_refl _))
      (.andI b.andE₁ (A.recover U _ _ hn hi act b.andE₂)))

#print axioms covers_of_separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
