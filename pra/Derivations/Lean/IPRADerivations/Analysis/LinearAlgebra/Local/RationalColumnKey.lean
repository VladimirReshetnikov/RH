import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Foundations.PositiveRadixPair

/-! # Packing a positive modulus and the residues of a column

For a modulus h between 1 and H there are at most H^d possible
residue columns. Store h−1 in the low digit of the combined key. -/

set_option autoImplicit false
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalColumnKey

open_ipra
open LeanProofs.IPRA.Foundations.PositiveRadixPair
  (pack subst_pack pack_lt index_congr index_pack word_congr word_pack)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey subst_rectKey rectKey_lt rectKey_quotient quotient)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d h k H : PTm n}

def key (X d h H : PTm n) := pack H h (rectKey X d one h)
def count (d H : PTm n) := H * pw H d

ipra_subst key [subst_pack,subst_rectKey]
ipra_subst count

theorem key_lt (X d : PTm n) (hp : Γ ⊢[PRAAx] le one h) (hc : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] lt (key X d h H) (count d H) :=
  pack_lt hp hc (lt_of_lt_of_le (rectKey_lt X d one hp)
    (pw_le_pw d (le_congr (Common.pw_one h).eqSymm (.eqRefl _) hc)))

theorem key_equal (hp : Γ ⊢[PRAAx] le one h) (hc : Γ ⊢[PRAAx] le h H)
    (kp : Γ ⊢[PRAAx] le one k) (kc : Γ ⊢[PRAAx] le k H)
    (eq : Γ ⊢[PRAAx] key X d h H ≐ key Y d k H) :
    Γ ⊢[PRAAx] (h ≐ k) ⋏ (rectKey X d one k ≐ rectKey Y d one k) := by
  have same := (index_pack (rectKey X d one h) hp hc).eqSymm.eqTrans
    ((index_congr (.eqRefl H) eq).eqTrans (index_pack (rectKey Y d one k) kp kc))
  have rows := (word_pack (rectKey X d one h) hp hc).eqSymm.eqTrans
    ((word_congr (.eqRefl H) eq).eqTrans (word_pack (rectKey Y d one k) kp kc))
  ipra_rw [same] at rows using [subst_rectKey]
  exact .andI same rows

theorem key_quotient (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hp : Γ ⊢[PRAAx] le one h) (hc : Γ ⊢[PRAAx] le h H)
    (kp : Γ ⊢[PRAAx] le one k) (kc : Γ ⊢[PRAAx] le k H)
    (eq : Γ ⊢[PRAAx] key X d h H ≐ key Y d k H) :
    Γ ⊢[PRAAx] (h ≐ k) ⋏ integerRect (quotient k X Y d) d one ⋏
      matEq (matSub X Y d one) (scaleMat (natCode k) (quotient k X Y d) d one) d one := by
  have r := key_equal hp hc kp kc eq
  exact .andI r.andE₁ (rectKey_quotient kp ix iy r.andE₂)

#print axioms subst_key
#print axioms subst_count
#print axioms key_lt
#print axioms key_equal
#print axioms key_quotient

end LeanProofs.IPRA.Analysis.RationalColumnKey
