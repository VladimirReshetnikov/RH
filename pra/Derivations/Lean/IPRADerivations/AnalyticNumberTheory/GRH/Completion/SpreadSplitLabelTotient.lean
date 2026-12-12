import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ProductBounds

/-! Bound the primitive fraction with an integer block length.
The bit length of p controls all the distinct prime divisors
of p^N - 1, with no approximation to a real logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors

open_ipra exports
open EulerProduct (eB pB F₁ F₂ inst2_e inst2_pB inst2_F₁ inst2_F₂ PP euler_product_at)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (p : PTm n) := succ (blog p)
def block (p N : PTm n) := two*(bits p*N+one)*N

ipra_subst bits [blog,subst_ap1]
ipra_subst block

theorem by_exponent (m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] le m (pw two d)) :
    Γ ⊢[PRAAx] le m ((d+one)*phi m) := by
  have h := estimate m hm
  have k := le_of_pw_two_le (le_trans h.andE₁ cap)
  ipra_le sl h.andE₂ + 𝔞 (phi m)*sl k

theorem bits_bound (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le p (pw two (bits p)) := by
  ipra_rw [Common.pos_of_one_le hp] using [subst_bits]
  exact le_of_lt (lt_blog _)

theorem totient (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    let B := pw p N
    Γ ⊢[PRAAx] le B (two*((bits p*N+one)*phi (monus B one))) := by
  intro B
  have low := le_trans hp (le_base_pw hn)
  have sub : Γ ⊢[PRAAx] le one (monus B one) := Common.one_le_monus_of_lt _ _ low
  have high : Γ ⊢[PRAAx] le B (pw two (bits p*N)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw N (bits_bound p (le_trans Common.one_le_two hp)))
  have h := by_exponent _ _ sub (le_trans (Common.monus_le_self B one) high)
  have e : Γ ⊢[PRAAx] B ≐ one + monus B one := eq_add_of_le (le_trans Common.one_le_two low)
  ipra_le 2*sl h + sl sub with natEq e.eqSymm

theorem primitive_rate (p N g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] le (phi (monus (pw p N) one)) (N*g)) :
    Γ ⊢[PRAAx] le (pw p N) (block p N*g) := by
  unfold block
  ipra_le sl (totient p N hp hn) + 2*(𝔞 (bits p)*𝔞 N+1)*sl h

#print axioms by_exponent
#print axioms bits_bound
#print axioms totient
#print axioms primitive_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.PrimeFactors
