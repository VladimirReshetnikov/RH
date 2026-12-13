import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerBezout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesLevel

/-! Produce the actual quotient Φ_d(X^r)/Φ_(rd)(X). Splitting the same binomial twice and using the Bézout identity avoids any factorization assumption over a field. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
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
open CyclotomicTowerSubstitution (compose compose_value)
open CoprimeStagesLists (bezout_product bezout_cofactor)
open CoprimeStagesLists (value_canonical)
open CoprimeStagesProducts (subst_phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicTowerSubstitution (subst_compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (d r : PTm n) :=
  plus (mul (compose (phi d) r) (fstT (coeffs d r d)))
    (mul (sndT (coeffs d r d)) (gauss (r*d) (r*d)))

ipra_subst quotient

theorem factor_point (d r z : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] evaluate (compose (phi d) r) z ≐
      qmul (evaluate (phi (r*d)) z) (evaluate (quotient d r) z) := by
  have e := (qmul_congr (.eqRefl (evaluate (gauss d d) (power z r)))
    (compose_value (phi d) r z hr)).eqTrans ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      ((split d _ hd).eqSymm.eqTrans ((pull_binomial r d z).eqSymm.eqTrans
        (split (r*d) z (Common.one_le_mul _ _ hr hd)))))
  exact (bezout_cofactor (bezout d r z hr) e (value_canonical _ _)).eqTrans
    (qmul_congr (.eqRefl _) ((plus_value _ _ z).eqTrans
      (qadd_congr (mul_value _ _ z) (mul_value _ _ z))).eqSymm)

theorem factor (d r : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] .all (evaluate (Syn.shift (compose (phi d) r)) (var 0) ≐
      qmul (evaluate (Syn.shift (phi (r*d))) (var 0)) (evaluate (Syn.shift (quotient d r)) (var 0))) := by
  ipra_enter with [hd,hr] using [subst_compose,subst_phi,subst_quotient]
  exact factor_point (Syn.shift d) (Syn.shift r) (var 0) hd hr

theorem quotient_length (d r : PTm n) :
    Γ ⊢[PRAAx] length (quotient d r) ≐ succ (pred (length (quotient d r))) := by
  refine CoprimeStagesLevel.length_positive_of_plus _ _ ?_
  exact le_congr (.eqRefl _) (GaussianRationalPolynomialProduct.product_length _ _ _ _).eqSymm
    (Common.succ_le_succ (zero_le _))

#print axioms factor_point
#print axioms factor
#print axioms quotient_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
