import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedPermutationCongruence
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Transferring divisibility between pointwise congruent sums

Use the identity permutation and scalar one. This form allows the
two arrays to carry unrelated parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L m : PTm n}

private theorem identity_gap (f g : ZB) (x y : PTm n) {i : PTm n}
    (hl : Γ ⊢[PRAAx] le one L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] zabs (f.val i x - g.val i y) ≐
      zabs (f.val (rem (one*i) L) x - ZT.ofNat one * g.val i y) := by
  have small := (Division.div_mod_of_lt (Common.pos_of_one_le hl) hi).andE₂
  have index := (rem_of_eq (one_mul i)).eqTrans small
  apply zabs_congr
  ipra_lc -ZB.toZ_val_congr f index (.eqRefl x)

theorem dvd_sum_of_congr (f g : ZB) (x y : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      dvd (Syn.shift m) (zabs (f.val (var 0) (Syn.shift x) - g.val (var 0) (Syn.shift y)))))
    (hg : Γ ⊢[PRAAx] dvd m (zabs (g.sum L y))) :
    Γ ⊢[PRAAx] dvd m (zabs (f.sum L x)) := by
  refine dvd_permuted_sum f g x y one hl hm (Gcd.coprime_symm (coprime_one L)) ?_ hg
  ipra_enter [hi] with [hl]
  exact dvd_congr (identity_gap f g _ _ hl hi) (h.allOpen.wk.impE hi)

#print axioms dvd_sum_of_congr

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
