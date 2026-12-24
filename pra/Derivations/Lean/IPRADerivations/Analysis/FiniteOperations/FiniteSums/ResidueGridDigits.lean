import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueHybrid
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateWord
import IPRADerivations.Foundations.WordZip

/-! # Coordinates of a line through a residue grid

At stage a the coarse word is combined with the current residue
word. As j varies and a advances from i to i+1, all digits except
digit i keep their values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L q d l j i a k : PTm n}

def trace (L q d r s i h l a j : PTm n) :=
  WordZip.join L q d ((h*L+j)*pw L i+l) (hybrid q r s a)

theorem trace_low (r s h l j : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] lt k d) (ki : Γ ⊢[PRAAx] lt k i) (ia : Γ ⊢[PRAAx] le i a) :
    Γ ⊢[PRAAx] digit (L*q) (trace L q d r s i h l a j) k ≐ digit L l k*q + digit q s k :=
  (WordZip.join_digit _ _ hL hq hk).eqTrans (congrAdd
    (congrMul (word_low h j l hL ki) (.eqRefl _)) (hybrid_low r s hq (lt_of_lt_of_le ki ia)))

theorem trace_mid (r s h a : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i d) (hl : Γ ⊢[PRAAx] lt l (pw L i)) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] digit (L*q) (trace L q d r s i h l a j) i ≐ q*j + digit q (hybrid q r s a) i :=
  (WordZip.join_digit _ _ hL hq hi).eqTrans (congrAdd
    ((congrMul (word_mid h hL hl hj) (.eqRefl _)).eqTrans (mul_comm _ _)) (.eqRefl _))

theorem trace_high (r s h : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] lt l (pw L i)) (hj : Γ ⊢[PRAAx] lt j L)
    (hk : Γ ⊢[PRAAx] lt k d) (ik : Γ ⊢[PRAAx] lt i k) (ai : Γ ⊢[PRAAx] le a (succ i)) :
    Γ ⊢[PRAAx] digit (L*q) (trace L q d r s i h l a j) k ≐
      digit L h (monus k (succ i))*q + digit q r k :=
  (WordZip.join_digit _ _ hL hq hk).eqTrans (congrAdd
    (congrMul (word_high h hL hl hj ik) (.eqRefl _)) (hybrid_high r s hq (le_trans ai ik)))

#print axioms trace_low
#print axioms trace_mid
#print axioms trace_high

end LeanProofs.IPRA.Analysis.ResidueGrid
