import IPRADerivations.Foundations.PrefixSum
import IPRADerivations.Foundations.NaturalGram

/-! # Summing a function of the initial digits

If the sum over suffixes of every fixed prefix is C times the
prefix weight, any additional test of the prefix preserves the factor C. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PrefixSum

open_ipra exports
open HighDigitSum (high_at high_sum)
open NaturalGram (dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P V x y C t : PTm n} {f g : PTm 2}

/-- Lift a test of a prefix to all extensions by reading the low digits. -/
def low (h : PTm 2) : PTm 2 :=
  inst2 h (rem (var 0) (fstT (var 1))) (sndT (var 1))

theorem low_at (h : PTm 2) (u P z : PTm n) :
    Γ ⊢[PRAAx] inst2 (low h) u (pairT P z) ≐ inst2 h (rem u P) z := by
  ipra_eval [low,subst_inst2]
  exact congrInst2 h (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem low_append (h : PTm 2) (v z : PTm n) (ht : Γ ⊢[PRAAx] lt t P) :
    Γ ⊢[PRAAx] inst2 (low h) (t + v * P) (pairT P z) ≐ inst2 h t z := by
  have hp := Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)
  exact (low_at _ _ _ _).eqTrans (congrInst2 _ (div_mod_unique_at (q := v) hp (by ipra_ring) ht).andE₂
    (.eqRefl _))

theorem extend_weight (f h : PTm 2) (V x z : PTm n) (ht : Γ ⊢[PRAAx] lt t P) :
    Γ ⊢[PRAAx] extensions (NaturalGram.terms (low h) f) t P V (pairT (pairT P z) x) ≐
      inst2 h t z * extensions f t P V x := by
  unfold extensions
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hv] with [ht] using [subst_inst2]
  refine (high_at _ _ _ _ _).eqTrans ((NaturalGram.terms_at _ _ _ _ _).eqTrans ?_)
  exact congrMul (low_append _ _ _ ht) (high_at _ _ _ _ _).eqSymm

theorem weighted_sum (h : PTm 2) (z : PTm n) (a : Γ ⊢[PRAAx] uniform f g P V x y C) :
    Γ ⊢[PRAAx] dot (low h) f (P * V) (pairT P z) x ≐ C * dot h g P z y := by
  unfold dot
  refine (high_sum _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [ht] with [a] using [subst_uniform]
  refine (pB_at _ _ _ _).eqTrans ((extend_weight _ _ _ _ _ ht).eqTrans ?_)
  refine (congrMul (.eqRefl _) (uniform_at a ht)).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (NaturalGram.terms_at _ _ _ _ _)).eqSymm)
  ipra_ring

#print axioms weighted_sum

end LeanProofs.IPRA.Foundations.PrefixSum
