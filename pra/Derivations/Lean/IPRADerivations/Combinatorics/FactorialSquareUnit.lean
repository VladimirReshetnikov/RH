import IPRADerivations.DiophantineNumberTheory.WilsonConverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # The unit part of the factorial of a prime square

Split `(pN)!` into blocks of length `p`. The last factors of the blocks
give `p^N N!`. Each remaining block is congruent to `(p−1)!` modulo `p`.
When `N = p`, Fermat reduces the product of these blocks to one copy
of `(p−1)!`. Wilson then gives the residue of its square.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Combinatorics.FactorialSquareUnit

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (fermat_at)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_prod_congr rem_mul_congr_both)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonConverse (wilson_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueFacts (neg_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

/-- The product from `p*i + 1` through `p*i + (p−1)`. -/
def block (p i : PTm n) :=
  ap2 (prodF (offB (succ (var 0)))) (pred p) (pairT (p * i) zero)

def blockBody : PTm 2 := block (var 1) (var 0)

theorem block_at (p i : PTm n) : Γ ⊢[PRAAx] inst2 blockBody i p ≐ block p i := by
  simp [inst2,blockBody,block]
  exact .eqRefl _

theorem blocks_succ (p i : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF blockBody) (succ i) p ≐ ap2 (prodF blockBody) i p * block p i :=
  (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) (block_at _ _))

theorem fact_block (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (i : PTm n) :
    Γ ⊢[PRAAx] fact (p * succ i) ≐ fact (p * i) * block p i * (p * succ i) := by
  have e : Γ ⊢[PRAAx] p * succ i ≐ succ (p * i + pred p) := by ipra_lc natEq hp
  refine (congrAp2 factF e (.eqRefl _)).eqTrans ((fact_succ _ _).eqTrans ?_)
  exact congrMul (prod_split_at (succ (var 0)) (p * i) (pred p) zero) e.eqSymm

/-- Extract the multiples of `p` in the first `N` complete blocks. -/
theorem fact_blocks (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (N : PTm n) :
    Γ ⊢[PRAAx] fact (p * N) ≐ pw p N * fact N * ap2 (prodF blockBody) N p := by
  ipra_induct N using [fact,pw]
  · ipra_rw [mul_zero, fact_zero, pw_zero, prod_zero]
    ipra_ring
  · ipra_step [ih] with [hp] using [fact,pw]
    ipra_rw [fact_block hp, ih, pw_succ, fact_succ, blocks_succ]
    ipra_ring

theorem block_rem (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (i : PTm n) :
    Γ ⊢[PRAAx] rem (block p i) p ≐ rem (fact (pred p)) p := by
  refine rem_prod_congr _ (succ (var 0)) hp ?_
  ipra_enter [hj] with [hp]
  refine (congrAp2 remF (inst2_offB_pair _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (k := Syn.shift i) hp).andE₂
  simp [inst2,Syn.shift]
  ipra_ring

theorem blocks_rem (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (N : PTm n) :
    Γ ⊢[PRAAx] rem (ap2 (prodF blockBody) N p) p ≐ rem (pw (fact (pred p)) N) p := by
  refine rem_prod_congr blockBody (var 1) hp ?_
  ipra_enter [hi] with [hp] using [fact]
  exact (congrAp2 remF (block_at _ _) (.eqRefl _)).eqTrans (block_rem hp _)

theorem fact_square_cofactor (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] quo (fact (p * p)) (pw p (p + one)) ≐ fact (pred p) * ap2 (prodF blockBody) p p := by
  have e : Γ ⊢[PRAAx] fact p ≐ fact (pred p) * p :=
    (congrAp2 factF hp (.eqRefl _)).eqTrans
      ((fact_succ _ _).eqTrans (congrMul (.eqRefl _) hp.eqSymm))
  refine Division.quo_eq_mul (Common.pos_pw hp _) ((fact_blocks hp p).eqTrans ?_)
  ipra_rw [e, pw_add, pw_one]
  ipra_ring

theorem fact_prime_square_cofactor_one (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (quo (fact (p * p)) (pw p (p + one))) p ≐ one := by
  have h := Common.pos_of_two_le hp.andE₁
  have w := (wilson_prime hp).eqTrans (Division.div_mod_of_lt h (Common.pred_lt h)).andE₂.eqSymm
  have b := (blocks_rem h p).eqTrans ((fermat_at hp _).eqTrans w)
  refine (congrAp2 remF (fact_square_cofactor h) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr_both h w b).eqTrans
    ((neg_sq hp.andE₁).eqTrans (Division.div_mod_of_lt h hp.andE₁).andE₂)

#print axioms fact_blocks
#print axioms blocks_rem
#print axioms fact_square_cofactor
#print axioms fact_prime_square_cofactor_one

end LeanProofs.IPRA.Combinatorics.FactorialSquareUnit
