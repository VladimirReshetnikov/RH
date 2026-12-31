import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicBlockMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMatrixBlocks

/-! # Coefficientwise congruence of cyclotomic target matrices -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (congr_trans congr_of_eq congr_symm rectMod)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_rows_at)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open QuadraticMonicBlocks (regular_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_mod (A B : QBody) (P U V x y p q K r s : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le one P)
    (hr : Γ ⊢[PRAAx] lt r (U*phi P)) (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y)) :
    Γ ⊢[PRAAx] QBody.congr ((target A).cell r s (pairT p (frameArgs P U V x)))
      ((target B).cell r s (pairT q (frameArgs P U V y))) K := by
  have rows := cyclotomic_rows_at P (phi P) (cyclotomic_degree_phi P hp)
  exact congr_trans (congr_of_eq hk (target_read A P U V x p r s))
    (congr_trans (regular_mod A B (cyclotomicRow P) (phi P) U _ _ K r s hk
      rows.andE₂.andE₂ rows.andE₁ rows.andE₂.andE₁ hr hs e)
      (congr_symm (congr_of_eq hk (target_read B P U V y q r s))))

#print axioms target_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
