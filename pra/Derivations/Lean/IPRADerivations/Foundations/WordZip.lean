import IPRADerivations.Foundations.ResidueWords
import IPRADerivations.Foundations.RadixUniqueness
import IPRADerivations.Core.RewriteTactics

/-! # Combining two words digit by digit

An A-digit and a B-digit form a single digit in radix A B. Reading
quotients and remainders separately recovers both words, including
at radix one and at length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Foundations.WordZip

open_ipra exports
open RuntimePermutationWords (digit subst_digit)
open FiniteSetExponential (rem_of_lt pair_lt pair_fst pair_snd)
open ResidueWords (code code_digit code_lt subst_code)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B N x y i : PTm n}

def joinDigit : PTm 2 :=
  let A := fstT (fstT (var 1))
  let B := sndT (fstT (var 1))
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  digit A x (var 0) * B + digit B y (var 0)

def join (A B N x y : PTm n) :=
  code joinDigit N (pairT (pairT A B) (pairT x y)) (A*B)

def readDigit (f : PR 2) : PTm 2 :=
  let A := fstT (fstT (var 1))
  let B := sndT (fstT (var 1))
  ap2 f (digit (A*B) (sndT (var 1)) (var 0)) B

def high (A B N z : PTm n) := code (readDigit quoF) N (pairT (pairT A B) z) A
def low (A B N z : PTm n) := code (readDigit remF) N (pairT (pairT A B) z) B

ipra_subst join [subst_code]
ipra_subst high [subst_code]
ipra_subst low [subst_code]

theorem joinDigit_at (A B x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 joinDigit i (pairT (pairT A B) (pairT x y)) ≐
      digit A x i * B + digit B y i := by
  ipra_eval [joinDigit,subst_digit]

theorem readDigit_at (f : PR 2) (A B z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (readDigit f) i (pairT (pairT A B) z) ≐
      ap2 f (digit (A*B) z i) B := by
  ipra_eval [readDigit,subst_digit]

theorem join_lt (N x y : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lt (join A B N x y) (pw (A*B) N) :=
  code_lt _ _ _ (Common.one_le_mul _ _ ha hb)

private theorem digit_lt (x i : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] lt (digit A x i) A :=
  (div_mod_at (Common.pos_of_one_le ha)).andE₂

theorem join_digit (x y : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit (A*B) (join A B N x y) i ≐ digit A x i * B + digit B y i := by
  have h := Common.one_le_mul _ _ ha hb
  exact (code_digit _ _ h hi).eqTrans ((congrAp2 remF (joinDigit_at _ _ _ _ _) (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_one_le h) (pair_lt (digit_lt _ _ ha) (digit_lt _ _ hb))))

theorem high_join (y : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hx : Γ ⊢[PRAAx] lt x (pw A N)) :
    Γ ⊢[PRAAx] high A B N (join A B N x y) ≐ x := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift A) (Syn.shift (high A B N (join A B N x y))) (var 0) ≐
      digit (Syn.shift A) (Syn.shift x) (var 0)) := by
    ipra_enter [hi] with [ha,hb] using [subst_high,subst_join,subst_digit]
    refine (code_digit _ _ ha hi).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le ha) (digit_lt _ _ ha)))
    exact (readDigit_at _ _ _ _ _).eqTrans ((congrAp2 quoF (join_digit _ _ ha hb hi) (.eqRefl _)).eqTrans
      (pair_fst (Common.pos_of_one_le hb) (digit_lt _ _ hb)))
  exact eq_of_digits _ _ _ _ ha (code_lt _ _ _ ha) hx (h.allOpen.wk.impE .hyp0)

theorem low_join (x : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hy : Γ ⊢[PRAAx] lt y (pw B N)) :
    Γ ⊢[PRAAx] low A B N (join A B N x y) ≐ y := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift B) (Syn.shift (low A B N (join A B N x y))) (var 0) ≐
      digit (Syn.shift B) (Syn.shift y) (var 0)) := by
    ipra_enter [hi] with [ha,hb] using [subst_low,subst_join,subst_digit]
    refine (code_digit _ _ hb hi).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le hb) (digit_lt _ _ hb)))
    exact (readDigit_at _ _ _ _ _).eqTrans ((congrAp2 remF (join_digit _ _ ha hb hi) (.eqRefl _)).eqTrans
      (pair_snd (Common.pos_of_one_le hb) (digit_lt _ _ hb)))
  exact eq_of_digits _ _ _ _ hb (code_lt _ _ _ hb) hy (h.allOpen.wk.impE .hyp0)

#print axioms join_digit
#print axioms high_join
#print axioms low_join

end LeanProofs.IPRA.Foundations.WordZip
