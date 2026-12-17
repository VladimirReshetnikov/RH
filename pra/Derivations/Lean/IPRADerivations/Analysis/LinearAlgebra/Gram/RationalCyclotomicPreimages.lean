import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicPermutations

/-! # Preimages of rows under the cyclotomic permutations -/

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

open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

def inverseIndex (N t : PTm n) := monus N (rem t N)

ipra_subst inverseIndex [subst_ap2]

theorem undo_shift (t j : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] rem (rem (t+j) N + inverseIndex N t) N ≐ rem j N := by
  have e := eq_add_of_le (le_of_lt (div_mod_at (x := t) pos).andE₂)
  have fold : Γ ⊢[PRAAx] rem t N + j + inverseIndex N t ≐ N*one + j := by
    unfold inverseIndex
    ipra_lc -natEq e
  have reduce := (Division.rem_idempotent (x := t+j) pos).eqTrans
    (rem_add_congr pos (Division.rem_idempotent pos).eqSymm (.eqRefl _))
  exact (rem_add_congr pos reduce (.eqRefl _)).eqTrans
    ((congrAp2 remF fold (.eqRefl _)).eqTrans (rem_add_mul pos _ _))

theorem rotate_moves (t j : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] moves (rotate N (inverseIndex N t)) N (rem j N) (rem (t+j) N) := by
  ipra_enter [hi] with [pos] using [moves,subst_entry,subst_rotate,subst_inverseIndex,subst_ap2]
  ipra_scope i sh _
  have e := rotate_at (inverseIndex (sh N) (sh t)) hi
  have f := undo_shift (sh t) (sh j) pos
  refine .andI (.impI ?_) (.impI ?_)
  · exact rem_add_cancel_right pos.wk hi.wk (div_mod_at pos.wk).andE₂
      (e.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans f.wk.eqSymm))
  · exact e.wk.eqTrans ((congrAp2 remF (congrAdd Prf.hyp0 (.eqRefl _)) (.eqRefl _)).eqTrans f.wk)

theorem reflect_reverse (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] rem (monus N i) N ≐ j) :
    Γ ⊢[PRAAx] i ≐ rem (monus N j) N := by
  have pos := Common.pos_of_one_le (a := N) (by ipra_le! with [hi])
  have a := (eq_add_of_le (le_of_lt hi)).eqSymm
  have b := (add_comm _ _).eqTrans (eq_add_of_le (le_of_lt hj)).eqSymm
  have ri := (Division.div_mod_of_lt pos hi).andE₂
  have rj := (Division.div_mod_of_lt pos hj).andE₂
  exact ri.eqSymm.eqTrans (rem_of_balanced_add pos a b (e.eqTrans rj.eqSymm) (.eqRefl _))

theorem reflect_moves (t : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] moves (reflect N) N (rem t N) (rem (inverseIndex N t) N) := by
  ipra_enter [hi] with [pos] using [moves,subst_entry,subst_reflect,subst_inverseIndex,subst_ap2]
  ipra_scope i sh _
  have ht := (div_mod_at (x := sh t) pos).andE₂
  have e := reflect_at hi
  refine .andI (.impI ?_) (.impI ?_)
  · exact reflect_reverse hi.wk ht.wk (e.wk.eqSymm.eqTrans .hyp0)
  · exact e.wk.eqTrans (reflect_reverse ht.wk hi.wk Prf.hyp0.eqSymm).eqSymm

#print axioms rotate_moves
#print axioms reflect_moves

end LeanProofs.IPRA.Analysis.RationalCyclotomic
