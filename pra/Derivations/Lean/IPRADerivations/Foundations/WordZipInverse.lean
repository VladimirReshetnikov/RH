import IPRADerivations.Foundations.WordZip

/-! # Splitting a word of product radix into its two components -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Foundations.WordZip

open_ipra exports
open RuntimePermutationWords (digit subst_digit)
open FiniteSetExponential (fst_lt pair_eta rem_of_lt)
open ResidueWords (code_digit code_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B N z i : PTm n}

theorem high_lt (B N z : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] lt (high A B N z) (pw A N) :=
  code_lt _ _ _ ha

theorem low_lt (A N z : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lt (low A B N z) (pw B N) :=
  code_lt _ _ _ hb

theorem high_digit (z : PTm n) (ha : Γ ⊢[PRAAx] le one A)
    (hb : Γ ⊢[PRAAx] le one B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit A (high A B N z) i ≐ quo (digit (A*B) z i) B := by
  have e : Γ ⊢[PRAAx] lt (digit (A*B) z i) (A*B) :=
    (div_mod_at (Common.pos_of_one_le (Common.one_le_mul _ _ ha hb))).andE₂
  exact (code_digit _ _ ha hi).eqTrans
    ((congrAp2 remF (readDigit_at _ _ _ _ _) (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le ha) (fst_lt (Common.pos_of_one_le hb) e)))

theorem low_digit (A z : PTm n) (hb : Γ ⊢[PRAAx] le one B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit B (low A B N z) i ≐ rem (digit (A*B) z i) B := by
  have h := Common.pos_of_one_le hb
  exact (code_digit _ _ hb hi).eqTrans
    ((congrAp2 remF (readDigit_at _ _ _ _ _) (.eqRefl _)).eqTrans (rem_of_lt h (div_mod_at h).andE₂))

theorem join_high_low (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] lt z (pw (A*B) N)) :
    Γ ⊢[PRAAx] join A B N (high A B N z) (low A B N z) ≐ z := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift (A*B)) (Syn.shift (join A B N (high A B N z) (low A B N z))) (var 0) ≐
      digit (Syn.shift (A*B)) (Syn.shift z) (var 0)) := by
    ipra_enter [hi] with [ha,hb] using [subst_digit,subst_join,subst_high,subst_low]
    exact (join_digit _ _ ha hb hi).eqTrans
      ((congrAdd (congrMul (high_digit _ ha hb hi) (.eqRefl _)) (low_digit _ _ hb hi)).eqTrans
        (pair_eta (Common.pos_of_one_le hb) _).eqSymm)
  exact eq_of_digits _ _ _ _ (Common.one_le_mul _ _ ha hb) (join_lt _ _ _ ha hb) hz (e.allOpen.wk.impE .hyp0)

#print axioms high_digit
#print axioms low_digit
#print axioms join_high_low

end LeanProofs.IPRA.Foundations.WordZip
