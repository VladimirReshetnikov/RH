import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeTest
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Constants
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! Use the degree-one word field for a primitive root modulo any prime. The generator and its power separation are computed in the arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open WordField (valid maximal subst_maximal power subst_power)

def generator (p : PTm n) := maximal p one zero
ipra_subst generator [subst_maximal]

theorem ground (hp : Γ ⊢[PRAAx] Primes.prime p) : Γ ⊢[PRAAx] valid p one zero :=
  .andI (le_congr (.eqRefl _) (test_of_prime hp).eqSymm (le_refl one))
    (.andI (le_refl _) (.andI (zero_lt_pw (le_trans Common.one_le_two hp.andE₁) one) (irred_one _ _)))

theorem word_power (hp : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] lt x p) (i : PTm n) :
    Γ ⊢[PRAAx] power p one zero x i ≐ rem (pw x i) p := by
  ipra_induct i using [subst_power,pw]
  · exact (WordField.initial _ _ _ _).eqTrans
      ((Euler.rem_small hp.andE₁ hp.andE₁).eqSymm.eqTrans
        (congrAp2 remF (pw_zero _).eqSymm (.eqRefl _)))
  · ipra_step [ih] with [hp,hx] using [Fermat.subst_prime,subst_power,pw]
    have h := ground hp
    have b := lt_congr (.eqRefl _) (pw_one _) (WordField.power_lt h (Syn.shift x) (var 0))
    refine (WordField.advance _ _ _ _ _).eqTrans ((WordField.scalar_product h b hx).eqTrans ?_)
    ipra_rw [ih,pw_succ,mul_comm (rem _ _),mul_comm (pw _ _)]
    exact Euler.rem_mul_rem hp.andE₁ _ _

theorem generator_spec (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] lt (generator p) p ⋏ neg (generator p ≐ zero) :=
  let g := (WordField.cyclic (ground hp)).andE₁
  .andI (lt_congr (.eqRefl _) (pw_one _) g.andE₁) g.andE₂

theorem primitive (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hi : Γ ⊢[PRAAx] lt i (monus p one)) (hj : Γ ⊢[PRAAx] lt j (monus p one))
    (same : Γ ⊢[PRAAx] rem (pw (generator p) i) p ≐ rem (pw (generator p) j) p) :
    Γ ⊢[PRAAx] i ≐ j := by
  have h := ground hp
  have a := (generator_spec hp).andE₁
  have e := congrMonus (pw_one (Γ:=Γ) p).eqSymm (.eqRefl one)
  exact WordField.injective h (WordField.cyclic h) (lt_congr (.eqRefl _) e hi)
    (lt_congr (.eqRefl _) e hj)
    ((word_power hp a i).eqTrans (same.eqTrans (word_power hp a j).eqSymm))

#print axioms generator_spec
#print axioms primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
