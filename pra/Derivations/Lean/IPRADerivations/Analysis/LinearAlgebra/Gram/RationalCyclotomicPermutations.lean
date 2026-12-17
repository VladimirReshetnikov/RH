import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicIndices

/-! # Rotation and reflection preserve the cyclotomic relations -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (rem_add_cancel_right rem_reflect_congr)
open RationalRowLookup

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j N t : PTm n}

def rotate (N a : PTm n) :=
  sequence (rem (var 0 + sndT (var 1)) (fstT (var 1))) N (pairT N a)

def reflect (N : PTm n) := sequence (rem (monus (var 1) (var 0)) (var 1)) N N

ipra_subst rotate [subst_sequence,subst_pairT]
ipra_subst reflect [subst_sequence]

theorem rotate_at (a : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rotate N a) i ≐ rem (i+a) N := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,PTm.subst_add,subst_fstT,subst_sndT,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair N a,snd_pair N a] using [subst_ap2]

theorem reflect_at (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (reflect N) i ≐ rem (monus N i) N := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,PTm.subst_monus,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact Prf.eqRefl (rem (monus N i) N)

theorem cycle_pos (h : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] h+s ≐ succ (pred (h+s)) :=
  Common.pos_of_one_le (by ipra_le! with [hs])

theorem ref_mod (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (e : Γ ⊢[PRAAx] rem i s ≐ rem j s) :
    Γ ⊢[PRAAx] entry (refs h s) (rem i (h+s)) ≐ entry (refs h s) (rem j (h+s)) := by
  have pos := cycle_pos h hs
  have factor : Γ ⊢[PRAAx] h+s ≐ s*(m+one) :=
    (congrAdd hm (.eqRefl _)).eqTrans (by ipra_ring)
  have drop (x : PTm n) := Division.rem_rem_of_mul (x := x) (Common.pos_of_one_le hs) pos factor
  exact ref_same (div_mod_at pos).andE₂ (div_mod_at pos).andE₂
    ((drop i).eqTrans (e.eqTrans (drop j).eqSymm))

theorem rotate_ok (a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] compatible (rotate (h+s) a) (refs h s) h s := by
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hs] using [valid,subst_entry,subst_rotate]
    ipra_scope i sh _
    exact lt_congr (rotate_at (sh a) hi).eqSymm (.eqRefl _) (div_mod_at (cycle_pos _ hs)).andE₂
  · ipra_enter [hi] with [hs,hm] using [subst_entry,subst_rotate,subst_refs]
    ipra_scope i sh _
    have ext := lt_of_lt_of_le hi (le_add_right _ (sh s))
    have high := (representative (ref_valid hs hm) ext).andE₂.andE₁
    ipra_rw [rotate_at (sh a) ext,rotate_at (sh a) high] using [subst_entry]
    exact ref_mod hs hm (rem_add_congr (Common.pos_of_one_le hs)
      (ref_remainder hs hm ext).eqSymm (.eqRefl _))

theorem reflect_ok (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] compatible (reflect (h+s)) (refs h s) h s := by
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hs] using [valid,subst_entry,subst_reflect]
    exact lt_congr (reflect_at hi).eqSymm (.eqRefl _) (div_mod_at (cycle_pos _ hs)).andE₂
  · ipra_enter [hi] with [hs,hm] using [subst_entry,subst_reflect,subst_refs]
    ipra_scope i sh _
    have ext := lt_of_lt_of_le hi (le_add_right _ (sh s))
    have high := (representative (ref_valid hs hm) ext).andE₂.andE₁
    ipra_rw [reflect_at ext,reflect_at high] using [subst_entry]
    exact ref_mod hs hm (rem_reflect_congr (Common.pos_of_one_le hs)
      (le_of_lt ext) (le_of_lt high) (ref_remainder hs hm ext).eqSymm)

#print axioms rotate_ok
#print axioms reflect_ok

end LeanProofs.IPRA.Analysis.RationalCyclotomic
