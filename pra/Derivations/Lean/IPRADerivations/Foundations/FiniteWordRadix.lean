import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SubstCommand

/-! # Copying a finite word into a larger alphabet

Keep the same number of places and the same digits. The integer
encoding can change with the radix. Copying back recovers the
original code whenever it was in range. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteSetExponential

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d b a i w : PTm n}

def recode (d b a w : PTm n) := code evT d a (pairT b w)

ipra_subst recode [LeanProofs.IPRA.Foundations.FiniteSetExponential.code,subst_ap2,subst_pairT]

theorem recode_lt (d b w : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] lt (recode d b a w) (pw a d) :=
  code_lt evT (Common.pos_of_one_le ha) d (pairT b w)

theorem recode_digit (w : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ba : Γ ⊢[PRAAx] le b a) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] dg a i (recode d b a w) ≐ dg b i w := by
  have e := evT_at (Γ := Γ) i b w
  have h := lt_of_lt_of_le (dg_lt (Common.pos_of_one_le hb) i w) ba
  exact (ev_curry_of_lt evT (Common.pos_of_one_le (le_trans hb ba)) hi
    (lt_congr e.eqSymm (.eqRefl _) h)).eqTrans e

theorem recode_back (hb : Γ ⊢[PRAAx] le one b) (ba : Γ ⊢[PRAAx] le b a)
    (hw : Γ ⊢[PRAAx] lt w (pw b d)) :
    Γ ⊢[PRAAx] recode d a b (recode d b a w) ≐ w := by
  refine Prf.eqTrans ?_ (curry_ev (Common.pos_of_one_le hb) hw)
  unfold recode LeanProofs.IPRA.Foundations.FiniteSetExponential.code
  apply sum_congr_bounded
  ipra_enter [hi] with [hb,ba] using [subst_pairT,subst_ap2]
  refine (cB_at evT _ _ _).eqTrans (.eqTrans ?_ (cB_at evT _ _ _).eqSymm)
  refine congrMul (congrAp2 remF ?_ (.eqRefl _)) (.eqRefl _)
  exact (evT_at _ _ _).eqTrans ((recode_digit _ hb ba hi).eqTrans (evT_at _ _ _).eqSymm)

#print axioms recode_lt
#print axioms recode_digit
#print axioms recode_back

end LeanProofs.IPRA.Foundations.FiniteSetExponential
