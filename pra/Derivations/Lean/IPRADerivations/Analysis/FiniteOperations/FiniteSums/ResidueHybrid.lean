import IPRADerivations.Foundations.BlockDigit
import IPRADerivations.Probability.ProductSplit

/-! # Replacing the low digits of a residue word

At stage `i`, the first `i` base-`q` digits come from `s` and all later digits
come from `r`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open RuntimePermutationWords (digit subst_digit digit_prefix digit_quotient)
open LeanProofs.IPRA.Probability.ProductPower (dg_low rem_lt'')
open LeanProofs.IPRA.Probability.ProductSplit (dg_high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i k d s : PTm n}

def hybrid (q r s i : PTm n) : PTm n :=
  quo r (pw q i) * pw q i + rem s (pw q i)

ipra_subst hybrid

theorem hybrid_zero (q r s : PTm n) : Γ ⊢[PRAAx] hybrid q r s zero ≐ r := by
  have low (x : PTm n) : Γ ⊢[PRAAx] rem x (pw q zero) ≐ zero :=
    (congrAp2 remF (.eqRefl x) (pw_zero q)).eqTrans (Division.rem_by_one x)
  exact (congrAdd (mul_comm _ _) ((low s).eqTrans (low r).eqSymm)).eqTrans
    (div_mod_eq r (pw q zero)).eqSymm

theorem hybrid_end (r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] lt r (pw q d)) (hs : Γ ⊢[PRAAx] lt s (pw q d)) :
    Γ ⊢[PRAAx] hybrid q r s d ≐ s := by
  have pos := Common.pos_of_one_le (pw_one_le hq d)
  exact (congrAdd (mul_eq_zero_of_left (b := pw q d) (Division.div_mod_of_lt pos hr).andE₁)
    (Division.div_mod_of_lt pos hs).andE₂).eqTrans (zero_add s)

theorem hybrid_low (r s : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] digit q (hybrid q r s i) k ≐ digit q s k :=
  (dg_low (a := quo r (pw q i)) (u := rem s (pw q i)) (Common.pos_of_one_le hq) hk).eqTrans
    (digit_prefix s hq hk)

theorem hybrid_high (r s : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] digit q (hybrid q r s i) k ≐ digit q r k := by
  have low := rem_lt'' (Common.pos_of_one_le (pw_one_le hq i)) s
  ipra_rw [eq_add_of_le hk] using [subst_digit, subst_hybrid]
  exact (dg_high (i := quo r (pw q i)) (l := monus k i) (Common.pos_of_one_le hq) low).eqTrans
    (digit_quotient r i (monus k i) hq)

#print axioms subst_hybrid
#print axioms hybrid_zero
#print axioms hybrid_end
#print axioms hybrid_low
#print axioms hybrid_high

end LeanProofs.IPRA.Analysis.ResidueGrid
