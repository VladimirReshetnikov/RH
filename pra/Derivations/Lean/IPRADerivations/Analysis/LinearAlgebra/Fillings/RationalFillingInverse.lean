import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalInverseFamily
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingIntegral
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingProduct

/-! # Inverse matrices for the columns of a filling

The widths may differ between columns. Pairing each matrix with
its own inverse gives an integral product in every column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalFullRankSolver (subst_fullColumns inverse_full inverse_product_integral)
open RationalMatrixAlgebra (subst_integralRect subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A d p : PTm n}

theorem inverse_independent (h : Γ ⊢[PRAAx] independent D A d) :
    Γ ⊢[PRAAx] independent D (inverse D A d) d := by
  unfold independent
  ipra_enter [hi] with [h] using [subst_independent,subst_entry,subst_size,subst_inverse,subst_fullColumns]
  ipra_scope i sh Δ shifting [D,A]
  ipra_rw [inverse_at D' A' hi] using [subst_fullColumns]
  exact inverse_full (independent_at h hi)

theorem inverse_integral (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] independent D A d) :
    Γ ⊢[PRAAx] integralInputs p D (product D (inverse D A d) A d) d := by
  unfold integralInputs
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_independent,subst_entry,subst_size,
    subst_product,subst_inverse,subst_integralRect]
  ipra_scope i sh Δ shifting [D,A,d]
  ipra_rw [product_at D' (inverse D' A' d') A' hi,inverse_at D' A' hi] using
    [subst_integralRect,subst_matMul]
  exact inverse_product_integral hp (independent_at h hi)

#print axioms inverse_independent
#print axioms inverse_integral

end LeanProofs.IPRA.Analysis.RationalFillingAction
