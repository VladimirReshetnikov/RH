import IPRADerivations.Algebra.PolynomialWords.AddTranslations
import IPRADerivations.Foundations.ResidueWords
import IPRADerivations.Foundations.BlockDigit
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.OrderTactics

/-! # Rectangular matrices of residues in column order

Each of k columns is an m-digit word. Reading the flattened digit
at j m + i gives entry (i,j). Extensionality and packing also work
when either dimension is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_block)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_eta fst_lt pair_lt)
open LeanProofs.IPRA.Foundations.ResidueWords (code subst_code code_lt code_digit)
open LeanProofs.IPRA.BlockSum (flatB flat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k A B i j : PTm n}

def size (p m k : PTm n) := pw (pw p m) k
def entry (p m A i j : PTm n) := digit p A (j*m+i)

/-- The body reads column first, then row. -/
def pack (f : PTm 3) (p m k x : PTm n) := code (flatB f) (k*m) (pairT m x) p

ipra_subst size
ipra_subst entry [subst_digit]
ipra_subst pack [subst_code]

theorem size_eq (p m k : PTm n) : Γ ⊢[PRAAx] size p m k ≐ pw p (k*m) :=
  (pw_pow p m k).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl _))

theorem entry_digit (A j : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry p m A i j ≐ digit p (digit (pw p m) A j) i := by
  unfold entry
  ipra_rw [mul_comm j m] using [subst_digit]
  exact (digit_block _ _ hp hi).eqSymm

theorem pack_lt (f : PTm 3) (m k x : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (pack f p m k x) (size p m k) :=
  lt_congr (.eqRefl _) (size_eq _ _ _).eqSymm (code_lt _ _ _ hp)

theorem pack_at (f : PTm 3) (x : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p m (pack f p m k x) i j ≐ rem (inst3 f j i x) p := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  exact (code_digit _ _ hp (pair_lt hj hi)).eqTrans (congrAp2 remF
    ((flat_at _ _ _ _).eqTrans (congrInst3 f (pair_fst pos hi) (pair_snd pos hi) (.eqRefl _)))
    (.eqRefl _))

def sameColumn (p m A B j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    entry (Syn.shift p) (Syn.shift m) (Syn.shift A) (var 0) (Syn.shift j) ≐
    entry (Syn.shift p) (Syn.shift m) (Syn.shift B) (var 0) (Syn.shift j))

def agree (p m k A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    sameColumn (Syn.shift p) (Syn.shift m) (Syn.shift A) (Syn.shift B) (var 0))

ipra_subst sameColumn [Syn.shift_subst,Syn.subst_shift,subst_entry]
ipra_subst agree [Syn.shift_subst,Syn.subst_shift,subst_sameColumn]

theorem agree_at (h : Γ ⊢[PRAAx] agree p m k A B) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p m A i j ≐ entry p m B i j := by
  have a : Γ ⊢[PRAAx] sameColumn p m A B j := by
    unfold agree at h
    ipra_elim h at j with [hj] using [subst_sameColumn]
  unfold sameColumn at a
  ipra_elim a at i with [hi] using [subst_entry]

private theorem agree_digit {t : PTm n} (h : Γ ⊢[PRAAx] agree p m k A B)
    (ht : Γ ⊢[PRAAx] lt t (k*m)) :
    Γ ⊢[PRAAx] digit p A t ≐ digit p B t := by
  have a := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ _) ht))
  have e := agree_at h ((div_mod_at (x := t) a).andE₂) (fst_lt a ht)
  ipra_rw [pair_eta a t] using [subst_digit]
  exact e

theorem ext (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m k)) (hb : Γ ⊢[PRAAx] lt B (size p m k))
    (h : Γ ⊢[PRAAx] agree p m k A B) : Γ ⊢[PRAAx] A ≐ B := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (k*m)) ⟶
      digit (Syn.shift p) (Syn.shift A) (var 0) ≐ digit (Syn.shift p) (Syn.shift B) (var 0)) := by
    ipra_enter [ht] with [h] using [subst_agree]
    exact agree_digit h ht
  exact word_ext hp (lt_congr (.eqRefl _) (size_eq _ _ _) ha)
    (lt_congr (.eqRefl _) (size_eq _ _ _) hb) (e.allOpen.wk.impE .hyp0)

#print axioms pack_at
#print axioms ext

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
