import IPRADerivations.Algebra.FiniteSeries.FrobeniusPower
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSum

/-! Iterated Frobenius distributes over any finite sum of jets, including
the empty sum. The exponent p^0 still applies first-power normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_frobenius_sum_iterate (f g : PTm 2) (p F R S N t x y e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift e)) ≐
          inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetPower p F R S N (jetSum f p F N t x) (pw p e) ≐ jetSum g p F N t y := by
  ipra_induct_upto t using [subst_jetPower,subst_jetSum,pw]
  · refine (jet_power_congr _ _ _ _ _ (jet_sum_zero f p F N x) (.eqRefl _)).eqTrans ?_
    have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
    exact (jet_zero_power _ _ _ _ _ _ pos).eqTrans (jet_sum_zero g p F N y).eqSymm
  · ipra_step [ih,hi] with [hp,hF,hR] using [subst_prime,subst_jetPower,subst_jetSum,pw]
    refine (jet_power_congr _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (jet_frobenius_iterate _ _ _ _ _ _ _ _ hp hF hR).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

#print axioms jet_frobenius_sum_iterate

end LeanProofs.IPRA.Algebra.FiniteSeries
