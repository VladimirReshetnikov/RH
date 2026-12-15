import IPRADerivations.Algebra.FiniteSeries.CorrectedCyclicProduct
import IPRADerivations.Algebra.FiniteSeries.MatrixRescale
import IPRADerivations.Algebra.FiniteSeries.ResidualRescale
import IPRADerivations.Algebra.FiniteSeries.CopyConstant

/-! # Pull back a residual table before a matrix product with constant row weights -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale_matrix_residual (q F R S p d L z u m w M A B C r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S u z ≐ coeffUnit q F R S)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B) :
    let N := wordLength d L
    let T := wordTable d L q F C
    let U := wordPreimage q F R S d L u T
    let W := copyWeights m w (constantWeights m r)
    let Y := matrixResidual q F R S p d L U (w*m) W A M
    Γ ⊢[PRAAx] wordRescale q F R S d L z Y ≐ jetMul q F R S N (wordDilation q F d L p T)
      (jetPower q F R S N (matrixProduct q F R S d L (w*m) M B) r) :=
  rescale_residual_forms matrixRowBody q F R S p d L z u (w*m) _
    (formData q F R S d L M) A B C r hq hF hR
    (copy_constant_weights m w r) (matrix_body_forms _ _ _ _ _ _ _ _) inv eq

#print axioms rescale_matrix_residual

end LeanProofs.IPRA.Algebra.FiniteSeries
