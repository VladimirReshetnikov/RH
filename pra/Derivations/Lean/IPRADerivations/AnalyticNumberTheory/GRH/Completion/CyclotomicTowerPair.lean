import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesPairwise
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness

/-! For j < d the polynomial Φ_(rd) is coprime to Φ_j(X^r). Use the shorter binomial X^(rj) − 1 in the existing Bézout identity. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_composition)
open CyclotomicFactorPrimeExact (binomial_value)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep binomial_split)
open CoprimeStagesPairwise (binomial_coprime binomial_congr pairA pairBeta)
open TerminalVacuumCyclotomicExactness (exact_through)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pull_binomial (r j z : PTm n) :
    Γ ⊢[PRAAx] evaluate (binomial (r*j)) z ≐ evaluate (binomial j) (power z r) :=
  (binomial_value _ _).eqTrans ((qsub_congr (power_composition z r j).eqSymm
    (.eqRefl _)).eqTrans (binomial_value _ _).eqSymm)

theorem split (m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (binomial m) z ≐
      qmul (evaluate (phi m) z) (evaluate (gauss m m) z) := by
  have h := binomial_split (pred m) z (exact_through _ (Γ := Γ))
  ipra_transport h with [(Common.pos_of_one_le hm).eqSymm]

def coefficient (d r j : PTm n) := pairA (pred (r*d)) (pred (r*j))
def multiplier (d r j : PTm n) := pairBeta (pred (r*d)) (pred (r*j))

ipra_subst coefficient
ipra_subst multiplier

theorem pair (d r j z : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hj : Γ ⊢[PRAAx] le one j) (hlt : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (coefficient d r j) z) (evaluate (phi (r*d)) z))
      (qmul (evaluate (multiplier d r j) z)
        (qmul (evaluate (phi j) (power z r)) (evaluate (gauss j j) (power z r)))) ≐ qone := by
  have hd := le_trans hj (le_of_lt hlt)
  have e := (Common.pos_of_one_le (Common.one_le_mul _ _ hr hd)).eqSymm
  have f := (Common.pos_of_one_le (Common.one_le_mul _ _ hr hj)).eqSymm
  have lt' := lt_congr f.eqSymm e.eqSymm (Order.mul_lt_mul_left hr hlt)
  refine Prf.eqTrans ?_ (binomial_coprime _ _ z (exact_through _) lt')
  have pulled := (evaluate_congr (binomial_congr f) (.eqRefl z)).eqTrans
    ((pull_binomial r j z).eqTrans (split j _ hj))
  refine qadd_congr (qmul_congr (.eqRefl _) (evaluate_congr ?_ (.eqRefl z)))
    (qmul_congr (.eqRefl _) pulled.eqSymm)
  ipra_congr (phi (var 0) : PTm 1) with [e.eqSymm]

#print axioms pull_binomial
#print axioms split
#print axioms pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
