import IPRADerivations.Algebra.FiniteSeries.FrobeniusMonomial
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.PowerLeading

/-! # Initial coefficients of the linear Frobenius solution

For the unit argument the series starts with z, and its square
starts with z² at every precision that contains this term. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_frobenius_leading (p F R S d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) (hd : Γ ⊢[PRAAx] lt one (succ d)) :
    let u := coeffUnit p F R S
    Γ ⊢[PRAAx] entry (linearFrobeniusSeries p F R S d u e) one ≐ u := by
  let u := coeffUnit p F R S
  have pos := le_trans Common.one_le_two hp.andE₁
  have lin := linear_frobenius_series p F R S d u e hp hF hR he
  have vanish := jet_vanish_power p F R S (succ d) _ one (pw p e) lin.andE₁
  have high := le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans hp.andE₁ (le_base_pw he))
  have first := (entry_congr (indeterminate_power p F R S (succ d) one hp.andE₁ hF hR)
    (.eqRefl _)).eqTrans (jet_monomial_hit _ _ _ _ _ _ hd (.eqRefl _))
  refine (entry_congr lin.andE₂ (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ hd).eqTrans ?_)
  refine (sum_congr _ _ first (jet_vanish_at _ _ _ _ _ _ vanish hd high)).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) (unit_square _ _ _ _ hp.andE₁ hF hR).eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans (unit_square _ _ _ _ hp.andE₁ hF hR))

theorem linear_frobenius_square_leading (p F R S d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) (hd : Γ ⊢[PRAAx] lt two (succ d)) :
    let u := coeffUnit p F R S
    let Y := linearFrobeniusSeries p F R S d u e
    Γ ⊢[PRAAx] entry (jetMul p F R S (succ d) Y Y) two ≐ u := by
  let u := coeffUnit p F R S
  have low := (linear_frobenius_series p F R S d u e hp hF hR he).andE₁
  have first := linear_frobenius_leading p F R S d e hp hF hR he
    (lt_of_le_of_lt Common.one_le_two hd)
  have sum : Γ ⊢[PRAAx] two ≐ one + one := by ipra_ring
  refine (entry_congr (.eqRefl _) sum).eqTrans ?_
  refine (jet_mul_leading _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) low low
    (lt_congr sum (.eqRefl _) hd)).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ first first).eqTrans (unit_square _ _ _ _ hp.andE₁ hF hR)

#print axioms linear_frobenius_leading
#print axioms linear_frobenius_square_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
