import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFiniteTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # Reduction of a principal change at a prime dividing the level -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val_eq_succ_pred_of_dvd)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixValuation (modAt lowerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {p m D K γ t u : PTm n}

theorem principal_change_one (h : Γ ⊢[PRAAx] principalChange L m D K γ t u)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd p K) :
    Γ ⊢[PRAAx] modAt p one (changeAt L p m D γ t u) (identityMat m) m m := by
  have pos := Common.pos_of_one_le hk
  exact lowerAt (Common.one_le_of_pos (val_eq_succ_pred_of_dvd hp.andE₁ pos hd))
    (principal_change_at h hp (dvd_le_of_pos hd pos))

#print axioms principal_change_one

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
