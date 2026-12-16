import IPRADerivations.Algebra.FiniteSeries.ScalarJets
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.TowerEvaluation

/-! # Evaluating a scalar jet is a packed evaluation

For a coded sequence `S`, the evaluation at `X` of the scalar image of `S` over
the first `F` terms, `Σ_{i<F} X^i · (S_i e₀)`, equals the packed evaluation
`Σ_{i<F} S_i · X^i` of `S` itself (`tower_eval_packed`). The two forms are used
on the two sides of the tower construction: the substitution and the Frobenius
root are stated for scalar images, the homomorphism induced by a root
(`EvaluationHom.monic_eval_hom`) for packed evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `X^i · e₀ = X^i`. -/
theorem power_mul_basis (q J r s X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] coeffMul q J r s (coeffPower q J r s X i) (basis q J zero) ≐ coeffPower q J r s X i := by
  have pos := le_trans Common.one_le_two hq
  have ub := MonicCoefficients.unit_basis q J r s hq hJ hr
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) ub.eqSymm).eqTrans ((coeff_mul_comm _ _ _ _ _ _ pos hJ).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hJ hr))

theorem scalar_term_packed (q J r s X N S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 towerBody i (crossData q J r s X (scalarImage q J N S) zero) ≐
      inst2 packedEvalTerm i (crossData q J r s X S zero) := by
  have pos := le_trans Common.one_le_two hq
  refine (tower_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr (.eqRefl _) (zero_add i)).eqTrans
    (scalar_image_at q J N S i hi))).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hJ).eqTrans ?_
  exact (scalar_right_congr q J _ (power_mul_basis q J r s X i hq hJ hr)).eqTrans
    (monic_eval_term q J r s X S i).eqSymm

/-- The evaluation of a scalar image is the packed evaluation of the sequence. -/
theorem tower_eval_packed (q J r s X F N S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hFN : Γ ⊢[PRAAx] le F N) :
    Γ ⊢[PRAAx] towerEval q J r s X F (scalarImage q J N S) ≐ packedEval q J r s X F S := by
  unfold towerEval towerTail packedEval
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hJ,hr,hFN] using [subst_crossData,subst_scalarImage]
  exact scalar_term_packed _ _ _ _ _ _ _ (var 0) hq hJ hr (lt_of_lt_of_le hi hFN)

#print axioms tower_eval_packed

end LeanProofs.IPRA.Algebra.FiniteSeries
