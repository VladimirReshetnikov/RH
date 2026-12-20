import IPRADerivations.Algebra.FiniteSeries.SquareLeadingModel

/-! # Agreement of the low rows at the model degree

Take `d = m` in `square_leading_of_rows_at`. The identity
`X·Ψ(U)² = Φ(U)` only needs to hold through row `2m`, so it can be
used at a longer length even when the higher rows differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_leading_of_rows (q F R S N A X Z U Φ Ψ m e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (curve : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z)
    (fixX : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) X ≐ X)
    (X0 : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z m) (hm1 : Γ ⊢[PRAAx] le one m)
    (h2m : Γ ⊢[PRAAx] lt (m+m) N)
    (lowU : Γ ⊢[PRAAx] jetVanish q F N U two) (leadU : Γ ⊢[PRAAx] entry U two ≐ coeffUnit q F R S)
    (fixΦ : Γ ⊢[PRAAx] jetAct q F R S (succ m) (coeffUnit q F R S) Φ ≐ Φ)
    (topΦ : Γ ⊢[PRAAx] entry Φ m ≐ coeffUnit q F R S)
    (constΨ : Γ ⊢[PRAAx] entry Ψ zero ≐ coeffUnit q F R S)
    (rows : Γ ⊢[PRAAx] sameThrough (jetMul q F R S N X
      (jetMul q F R S N (evalJet q F R S e N U Ψ) (evalJet q F R S e N U Ψ)))
      (evalJet q F R S m N U Φ) (m + m)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S (entry Z m) (entry Z m)) ≐
      coeffUnit q F R S :=
  square_leading_of_rows_at q F R S N A X Z U Φ Ψ m e m hq hF hR curve fixX X0 hZ hm1 h2m
    lowU leadU (le_refl m) fixΦ topΦ constΨ rows

#print axioms square_leading_of_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
