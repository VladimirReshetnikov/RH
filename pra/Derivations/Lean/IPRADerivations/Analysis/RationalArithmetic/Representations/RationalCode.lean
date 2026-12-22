import IPRADerivations.Core.CommonLemmas

/-!
# Codes for signed rationals

A scalar code pairs the two parts of a signed numerator with the predecessor
of its denominator. Decoding any input gives a positive denominator.
Encoding preserves both numerator parts and every positive denominator.
These operations retain their original names in `RationalSupMetric` and
`RationalNormalForm` so that vector and scalar clients share one encoding.
-/

namespace LeanProofs.IPRA.Analysis.RationalSupMetric

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numeratorOf (c : PTm n) : ZT n := ⟨fstT (fstT c), sndT (fstT c)⟩
def denominatorOf (c : PTm n) : PTm n := succ (sndT c)

ipra_subst numeratorOf [ZT.subst]
ipra_subst denominatorOf

theorem denominatorOf_positive (c : PTm n) : Γ ⊢[PRAAx] le one (denominatorOf c) :=
  Common.one_le_succ (sndT c)

/-- Every signed numerator and every positive denominator can be encoded. -/
def rationalCode (a : ZT n) (b : PTm n) : PTm n := pairT (pairT a.pos a.neg) (pred b)

ipra_subst rationalCode [ZT.subst]

theorem rationalCode_parts (a : ZT n) (D : PTm n) :
    Γ ⊢[PRAAx] ((numeratorOf (rationalCode a D)).pos ≐ a.pos) ⋏
      ((numeratorOf (rationalCode a D)).neg ≐ a.neg) :=
  .andI (fst_pair _ _).fstE
    (fst_pair _ _).sndE

theorem rationalCode_numerator (a : ZT n) (b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf (rationalCode a b)) a := by
  have parts := rationalCode_parts (Γ := Γ) a b
  exact congrAdd parts.andE₁ parts.andE₂.eqSymm

theorem rationalCode_denominator (a : ZT n) (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] denominatorOf (rationalCode a b) ≐ b :=
  (congrSucc (snd_pair _ _)).eqTrans (Common.pos_of_one_le hb).eqSymm

end LeanProofs.IPRA.Analysis.RationalSupMetric

namespace LeanProofs.IPRA.Analysis.RationalNormalForm

open_ipra
open RationalSupMetric (rationalCode numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias code_parts := RationalSupMetric.rationalCode_parts

theorem code_reconstructed (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rationalCode a D ≐
      rationalCode (numeratorOf (rationalCode a D)) (denominatorOf (rationalCode a D)) := by
  have parts := code_parts (Γ := Γ) a D
  exact (congrPairT (congrPairT (Prf.andE₁ parts) (Prf.andE₂ parts))
    (congrPred (RationalSupMetric.rationalCode_denominator a D hD))).eqSymm

end LeanProofs.IPRA.Analysis.RationalNormalForm
