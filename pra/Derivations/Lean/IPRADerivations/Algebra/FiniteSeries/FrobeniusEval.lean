import IPRADerivations.Algebra.FiniteSeries.FrobeniusScalars
import IPRADerivations.Algebra.FiniteSeries.TowerEvaluation

/-! # Frobenius commutes with evaluating a polynomial over `𝔽_p`

In a monic packet of prime modulus `p`, for a number sequence `P` and any
element `Z`, the `p^m`-power of the evaluation of the scalar image of `P` at
`Z` is its evaluation at `Z^(p^m)` (`frobenius_eval`). Each term
`Z^j · (P_j e₀)` goes to `(Z^(p^m))^j · (P_j e₀)` by `power_of_product`,
`coeff_power_mul` and Fermat for the scalar (`scalar_fermat_pow`), and the sum is
respected by `frobenius_add`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The claim at `K` terms. -/
def frobeniusEvalFm (p F R S Z N P m K : PTm n) : Fm PTm n :=
  coeffPower p F R S (towerEval p F R S Z K (scalarImage p F N P)) (pw p m) ≐
    towerEval p F R S (coeffPower p F R S Z (pw p m)) K (scalarImage p F N P)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] in
ipra_subst frobeniusEvalFm [subst_coeffPower,subst_towerEval,subst_scalarImage,pw]

/-- One term: `(Z^K · c e₀)^(p^m) = (Z^(p^m))^K · c e₀`. -/
theorem frobenius_term (p F R S Z c m K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffMul p F R S (coeffPower p F R S Z K) (coeffScale p F c (basis p F zero))) (pw p m) ≐
      coeffMul p F R S (coeffPower p F R S (coeffPower p F R S Z (pw p m)) K) (coeffScale p F c (basis p F zero)) := by
  have h2 := hp.andE₁
  refine (power_of_product _ _ _ _ _ _ _ h2 hF hR).eqTrans (mul_pair_congr _ _ _ _ ?_ (scalar_fermat_pow p F R S c m hp hF hR))
  refine (coeff_power_mul _ _ _ _ _ _ _ h2 hF hR).eqSymm.eqTrans ?_
  refine (power_exponent_congr _ _ _ _ _ (mul_comm K (pw p m))).eqTrans ?_
  exact coeff_power_mul _ _ _ _ _ _ _ h2 hF hR

theorem frobenius_eval_step (p F R S Z N P m K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hK : Γ ⊢[PRAAx] lt K N) (ih : Γ ⊢[PRAAx] frobeniusEvalFm p F R S Z N P m K) :
    Γ ⊢[PRAAx] frobeniusEvalFm p F R S Z N P m (succ K) := by
  unfold frobeniusEvalFm at ih ⊢
  have at_K := scalar_image_at p F N P K hK
  refine (power_base_congr' _ _ _ _ _ (tower_eval_succ _ _ _ _ _ _ _)).eqTrans ?_
  refine (frobenius_add _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (tower_eval_succ _ _ _ _ _ _ _).eqSymm
  refine sum_congr _ _ ih ?_
  refine (power_base_congr' _ _ _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) at_K)).eqTrans ?_
  exact (frobenius_term p F R S Z (entry P K) m K hp hF hR).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) at_K.eqSymm)

/-- Frobenius commutes with the evaluation of a scalar image. -/
theorem frobenius_eval (p F R S Z N P m K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hK : Γ ⊢[PRAAx] le K N) :
    Γ ⊢[PRAAx] frobeniusEvalFm p F R S Z N P m K := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hm : Γ ⊢[PRAAx] le one (pw p m) := pw_one_le pos m
  have base : Γ ⊢[PRAAx] frobeniusEvalFm p F R S Z N P m zero := by
    unfold frobeniusEvalFm
    refine (power_base_congr' _ _ _ _ _ (tower_eval_zero _ _ _ _ _ _)).eqTrans ?_
    refine Prf.eqTrans ?_ (tower_eval_zero _ _ _ _ _ _).eqSymm
    refine (power_exponent_congr _ _ _ _ _ (Common.pos_of_one_le hm)).eqTrans ?_
    exact (coeff_power_succ _ _ _ _ _ _).eqTrans (empty_product _ _ _ _ _)
  ipra_induct_upto K using [subst_frobeniusEvalFm]
  · exact base
  · ipra_step [ih,less] with [base,hp,hF,hR,hK] using [subst_frobeniusEvalFm]
    exact frobenius_eval_step _ _ _ _ _ _ _ _ (var 0) hp hF hR (lt_of_lt_of_le less hK) ih

#print axioms frobenius_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
