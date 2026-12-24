import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.BooleanBits
import IPRADerivations.Foundations.FiniteQueryTable
import IPRADerivations.Foundations.SignedLexEntries

/-! # A computable test for signed lexicographic order

The inner product tests agreement before a given position. The outer
product requires a weak comparison at every position with a tied prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra
open BooleanBits FiniteQueryTable

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y i d : PTm n}

def cross (f : ZT 2) (X Y i : PTm n) := inst2 f.pos i X + inst2 f.neg i Y

def sameBit (f : ZT 2) (X Y i : PTm n) := eqb (cross f X Y i) (cross f Y X i)
def weakBit (f : ZT 2) (X Y i : PTm n) := eqb (monus (cross f X Y i) (cross f Y X i)) zero

def sameBody (f : ZT 2) : PTm 2 := sameBit f (fstT (var 1)) (sndT (var 1)) (var 0)
def agreeBit (f : ZT 2) (X Y d : PTm n) := ap2 (prodF (sameBody f)) d (pairT X Y)

def lexBody (f : ZT 2) : PTm 2 :=
  bimp (agreeBit f (fstT (var 1)) (sndT (var 1)) (var 0))
    (weakBit f (fstT (var 1)) (sndT (var 1)) (var 0))

def lexBit (f : ZT 2) (X Y d : PTm n) := ap2 (prodF (lexBody f)) d (pairT X Y)

ipra_subst cross [subst_inst2]
ipra_subst sameBit [subst_eqb,subst_cross]
ipra_subst weakBit [subst_eqb,subst_cross]
ipra_subst agreeBit [subst_ap2,subst_pairT]
ipra_subst lexBit [subst_ap2,subst_pairT]

theorem sameBody_at (f : ZT 2) (X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sameBody f) i (pairT X Y) ≐ sameBit f X Y i := by
  ipra_eval! [sameBody,sameBit,cross,subst_eqb,subst_inst2]

theorem lexBody_at (f : ZT 2) (X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lexBody f) i (pairT X Y) ≐ bimp (agreeBit f X Y i) (weakBit f X Y i) := by
  ipra_eval! [lexBody,bimp,bor,bnot,agreeBit,weakBit,cross,subst_ap2,subst_eqb,subst_inst2]

private theorem product_cases {F : PTm 2} {z : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      le (inst2 F (var 0) (Syn.shift z)) one)) :
    Γ ⊢[PRAAx] Bit (ap2 (prodF F) d z) := by
  have hi := le_congr (.eqRefl _) (pw_base_one d) (prod_le_pow_of_bounded F z d one (by simpa [Syn.shift] using h))
  exact .orE (lt_or_eq_of_le hi)
    (.orI₁ (le_antisymm (Common.le_of_lt_succ Prf.hyp0) (zero_le _))) (.orI₂ Prf.hyp0)

private theorem sameBody_le (f : ZT 2) (X Y i : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (sameBody f) i (pairT X Y)) one :=
  le_congr (sameBody_at f X Y i).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)

private theorem lexBody_le (f : ZT 2) (X Y i : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (lexBody f) i (pairT X Y)) one :=
  le_congr (lexBody_at f X Y i).eqSymm (.eqRefl _) (Common.monus_le_self _ _)

theorem agreeBit_cases (f : ZT 2) (X Y d : PTm n) : Γ ⊢[PRAAx] Bit (agreeBit f X Y d) := by
  unfold agreeBit
  apply product_cases
  ipra_enter [_hi] using [subst_pairT]
  exact sameBody_le f _ _ _

theorem lexBit_cases (f : ZT 2) (X Y d : PTm n) : Γ ⊢[PRAAx] Bit (lexBit f X Y d) := by
  unfold lexBit
  apply product_cases
  ipra_enter [_hi] using [subst_pairT]
  exact lexBody_le f _ _ _

private theorem agree_of_bit (h : Γ ⊢[PRAAx] agreeBit f X Y d ≐ one) :
    Γ ⊢[PRAAx] agree f X Y d := by
  unfold agree
  ipra_enter [hi] with [h] using [subst_agreeBit,subst_same]
  have e := table_entry (sameBody f) (sameBody_le f _ _ _) hi h
  exact Common.eq_of_eqb ((sameBody_at f _ _ _).eqSymm.eqTrans e)

private theorem bit_of_agree (h : Γ ⊢[PRAAx] agree f X Y d) :
    Γ ⊢[PRAAx] agreeBit f X Y d ≐ one := by
  unfold agreeBit
  apply table_good
  ipra_enter [hi] with [h] using [subst_agree,subst_pairT]
  exact (sameBody_at f _ _ _).eqTrans (eqb_of_eq (agree_at h hi))

theorem agreeBit_iff (f : ZT 2) (X Y d : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (agreeBit f X Y d ≐ one) (agree f X Y d) :=
  Prf.iffI (.impI (agree_of_bit Prf.hyp0)) (.impI (bit_of_agree Prf.hyp0))

private theorem clause_iff (f : ZT 2) (X Y i : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bimp (agreeBit f X Y i) (weakBit f X Y i) ≐ one)
      (agree f X Y i ⟶ weak f X Y i) := by
  have a := agreeBit_cases (Γ := Γ) f X Y i
  have b : Γ ⊢[PRAAx] Bit (weakBit f X Y i) := Common.eqb_zero_or_one _ _
  refine Prf.iffI (.impI (.impI ?_)) (.impI ?_)
  · exact .orE (cases_of_bimp a.wk.wk b.wk.wk Prf.hyp1)
      (BoundedFormulas.clash _ Prf.hyp0 (bit_of_agree Prf.hyp1)) (Common.eq_of_eqb Prf.hyp0)
  · refine (bimp_iff a.wk b.wk).iffMpr (.orE a.wk (.orI₁ Prf.hyp0) (.orI₂ ?_))
    exact eqb_of_eq (Prf.impE Prf.hyp1 (agree_of_bit Prf.hyp0))

private theorem lex_of_bit (h : Γ ⊢[PRAAx] lexBit f X Y d ≐ one) :
    Γ ⊢[PRAAx] lex f X Y d := by
  unfold lex
  ipra_enter [hi,eq] with [h] using [subst_lexBit,subst_agree,subst_weak]
  have e := table_entry (lexBody f) (lexBody_le f _ _ _) hi h
  exact ((clause_iff f _ _ _).iffMp ((lexBody_at f _ _ _).eqSymm.eqTrans e)).impE eq

private theorem bit_of_lex (h : Γ ⊢[PRAAx] lex f X Y d) :
    Γ ⊢[PRAAx] lexBit f X Y d ≐ one := by
  unfold lexBit
  apply table_good
  ipra_enter [hi] with [h] using [subst_lex,subst_pairT]
  exact (lexBody_at f _ _ _).eqTrans
    ((clause_iff f _ _ _).iffMpr (.impI (lex_at h.wk hi.wk Prf.hyp0)))

theorem lexBit_iff (f : ZT 2) (X Y d : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (lexBit f X Y d ≐ one) (lex f X Y d) :=
  Prf.iffI (.impI (lex_of_bit Prf.hyp0)) (.impI (bit_of_lex Prf.hyp0))

#print axioms subst_agreeBit
#print axioms subst_lexBit
#print axioms sameBody_at
#print axioms lexBody_at
#print axioms agreeBit_cases
#print axioms agreeBit_iff
#print axioms lexBit_cases
#print axioms lexBit_iff

end LeanProofs.IPRA.Foundations.SignedLex
