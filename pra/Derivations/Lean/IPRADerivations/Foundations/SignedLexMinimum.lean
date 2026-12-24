import IPRADerivations.Foundations.FiniteMinimum
import IPRADerivations.Foundations.SignedLexBit
import IPRADerivations.Foundations.SignedLexTransitivity

/-! # Lexicographic minimum of an indexed family of signed sequences

The family reads its index and one parameter. The comparison uses
the same parameter together with the common sequence length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y Z d i j : PTm n}

open FiniteMinimum (laws row composeRow subst_composeRow winner subst_winner winner_lt winner_le)

variable {F : PTm 2} {N z k : PTm n}

def compareBody (f : ZT 2) (F : PTm 2) : PTm 3 :=
  let d := fstT (var 2 : PTm 3)
  let z := sndT (var 2 : PTm 3)
  lexBit f (inst2 F (var 0) z) (inst2 F (var 1) z) d

theorem compare_at (f : ZT 2) (F : PTm 2) (d z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (compareBody f F) i j (pairT d z) ≐
      lexBit f (inst2 F i z) (inst2 F j z) d := by
  ipra_eval! [compareBody,subst_lexBit,subst_inst2]

theorem comparison_iff (f : ZT 2) (F : PTm 2) (d z i j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (inst3 (compareBody f F) i j (pairT d z) ≐ one)
      (lex f (inst2 F i z) (inst2 F j z) d) := by
  apply Prf.iffI
  · exact .impI ((lexBit_iff _ _ _ _).iffMp ((compare_at _ _ _ _ _ _).eqSymm.eqTrans Prf.hyp0))
  · exact .impI ((compare_at _ _ _ _ _ _).eqTrans ((lexBit_iff _ _ _ _).iffMpr Prf.hyp0))

private theorem compare_total (f : ZT 2) (F : PTm 2) (d z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (compareBody f F) i j (pairT d z) ≐ one ⋎
      inst3 (compareBody f F) j i (pairT d z) ≐ one :=
  .orE (lex_total f (inst2 F i z) (inst2 F j z) d)
    (.orI₁ ((comparison_iff _ _ _ _ _ _).iffMpr Prf.hyp0))
    (.orI₂ ((comparison_iff _ _ _ _ _ _).iffMpr Prf.hyp0))

private theorem compare_trans (h : Γ ⊢[PRAAx] inst3 (compareBody f F) i j (pairT d z) ≐ one)
    (g : Γ ⊢[PRAAx] inst3 (compareBody f F) j k (pairT d z) ≐ one) :
    Γ ⊢[PRAAx] inst3 (compareBody f F) i k (pairT d z) ≐ one :=
  (comparison_iff _ _ _ _ _ _).iffMpr (lex_trans
    ((comparison_iff _ _ _ _ _ _).iffMp h) ((comparison_iff _ _ _ _ _ _).iffMp g))

theorem compare_laws (f : ZT 2) (F : PTm 2) (N d z : PTm n) :
    Γ ⊢[PRAAx] laws (compareBody f F) N (pairT d z) := by
  unfold laws row
  ipra_enter [_hi,_hj] using [subst_inst3,subst_pairT,subst_composeRow]
  refine .andI (compare_total _ _ _ _ _ _) ?_
  unfold composeRow
  ipra_enter [_hk,h,g] using [subst_inst3,subst_pairT]
  exact compare_trans h g

def leastIndex (f : ZT 2) (F : PTm 2) (N d z : PTm n) :=
  winner (compareBody f F) N (pairT d z)

ipra_subst leastIndex [subst_winner,subst_pairT]

theorem leastIndex_lt (f : ZT 2) (F : PTm 2) (d z : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (leastIndex f F N d z) N :=
  winner_lt _ _ hN

theorem leastIndex_le (f : ZT 2) (F : PTm 2) (d z : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lex f (inst2 F (leastIndex f F N d z) z) (inst2 F j z) d :=
  (comparison_iff _ _ _ _ _ _).iffMp (winner_le (compare_laws f F N d z) hj)

#print axioms compare_laws
#print axioms leastIndex_lt
#print axioms leastIndex_le

end LeanProofs.IPRA.Foundations.SignedLex
