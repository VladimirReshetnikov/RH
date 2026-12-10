import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalNearScale

/-!
# The scale of the cofinal near bound is constant on a dyadic block of cutoffs

`PrimeRemainderCofinalNearScale.atNear s k t` configures its source at the scale

  `chosenNearScale k e = 2 ^ ⌊blog k / e⌋`,   `e = nearExponent t = 62501 + 214 t`,

where `blog k` is the binary floor logarithm of the cutoff `k`. For an exponent `e ≥ 1` and a block
index `j`, the cutoffs of the block

  `2 ^ (e j) ≤ k < 2 ^ (e (j + 1))`                (`blockStart e j ≤ k < blockEnd e j`)

are exactly the positive cutoffs with `⌊blog k / e⌋ = j`. This module derives, for arbitrary terms in
an arbitrary context:

* `quotient_log_unique`: on the block, `quo (blog k) e ≐ j`;
* `chosen_scale_on_block`: on the block, `chosenNearScale k e ≐ 2 ^ j`;
* `chosen_scale_agree`: two cutoffs of the same block, read with provably equal exponents, have
  provably equal chosen scales;
* `block_of_cutoff`: every positive cutoff `k` lies in the block of index `quo (blog k) e`, so the
  block of a representative cutoff `n₀` is `blockStart e (quo (blog n₀) e) ≤ k < blockEnd …`.

The block is NOT the interval `a ^ e ≤ k < a ^ (e + 1)` of
`PrimeRemainderAdmissibleScale.chosen_near_scale_bounds` (with `a = 2 ^ j`). That interval is
`2 ^ (e j) ≤ k < 2 ^ (e j + j)`; for `e ≤ j`, the range of that lemma, it contains the block of
index `j` and continues through the following blocks up to the exponent `e j + j`, and only the
cutoffs of its first block have the scale `a`. One block has the ratio `2 ^ e` between its ends.

Nothing is assumed here beyond the displayed inequalities.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_succ le_of_pw_two_lt_succ lt_blog_all)
open PrimeRemainderAdmissibleScale (chosenNearScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first cutoff of the block of index `j` at the exponent `e`. -/
def blockStart (e j : PTm n) : PTm n := pw two (e*j)

/-- The first cutoff after the block of index `j` at the exponent `e`. -/
def blockEnd (e j : PTm n) : PTm n := pw two (e*succ j)

ipra_subst blockStart
ipra_subst blockEnd

/-- **Uniqueness of the floor-log quotient on a block.** -/
theorem quotient_log_unique (k e j : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (lo : Γ ⊢[PRAAx] le (blockStart e j) k) (hi : Γ ⊢[PRAAx] lt k (blockEnd e j)) :
    Γ ⊢[PRAAx] quo (blog k) e ≐ j :=
  let epos := Common.pos_of_one_le he
  let top := Common.pos_of_one_le (Common.one_le_mul e (succ j) he (Common.one_le_succ j))
  le_antisymm
    (Common.le_of_lt_succ (Division.quo_lt_of_lt_mul epos (lt_congr (.eqRefl _) top.eqSymm
      (Common.lt_succ_of_le (le_of_pw_two_lt_succ (lt_congr (.eqRefl _)
        (congrAp2 powF top (.eqRefl two)) (lt_of_le_of_lt
          (blog_le_of_succ (Common.pos_of_one_le (le_trans (pw_one_le (Common.one_le_succ one) (e*j)) lo)))
          hi)))))))
    (Division.le_quo_of_mul_le epos (le_of_pw_two_lt_succ (lt_of_le_of_lt lo (lt_blog_all k))))

/-- On the block of index `j` the chosen scale is `2 ^ j`. -/
theorem chosen_scale_on_block (k e j : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (lo : Γ ⊢[PRAAx] le (blockStart e j) k) (hi : Γ ⊢[PRAAx] lt k (blockEnd e j)) :
    Γ ⊢[PRAAx] chosenNearScale k e ≐ pw two j :=
  congrAp2 powF (quotient_log_unique k e j he lo hi) (.eqRefl two)

/-- **Two cutoffs of one block have the same chosen scale**, also when the two exponents are only
provably equal. -/
theorem chosen_scale_agree (k k' e e' j : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (ee : Γ ⊢[PRAAx] e' ≐ e)
    (lo : Γ ⊢[PRAAx] le (blockStart e j) k) (hi : Γ ⊢[PRAAx] lt k (blockEnd e j))
    (lo' : Γ ⊢[PRAAx] le (blockStart e j) k') (hi' : Γ ⊢[PRAAx] lt k' (blockEnd e j)) :
    Γ ⊢[PRAAx] chosenNearScale k' e' ≐ chosenNearScale k e :=
  (congrAp2 powF (congrAp2 quoF (.eqRefl (blog k')) ee) (.eqRefl two)).eqTrans
    ((chosen_scale_on_block k' e j he lo' hi').eqTrans
      (chosen_scale_on_block k e j he lo hi).eqSymm)

/-- Every positive cutoff lies in the block of its own floor-log quotient. -/
theorem block_of_cutoff (k e : PTm n) (hk : Γ ⊢[PRAAx] le one k) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le (blockStart e (quo (blog k) e)) k ⋏ lt k (blockEnd e (quo (blog k) e)) :=
  let epos := Common.pos_of_one_le he
  .andI
    (le_trans (pw_le_pw_exp (Common.one_le_succ one) (Division.mul_quo_le epos))
      (blog_le_of_succ (Common.pos_of_one_le hk)))
    (lt_of_lt_of_le (lt_blog_all k)
      (pw_le_pw_exp (Common.one_le_succ one) (Division.lt_mul_succ_quo epos)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockScale
