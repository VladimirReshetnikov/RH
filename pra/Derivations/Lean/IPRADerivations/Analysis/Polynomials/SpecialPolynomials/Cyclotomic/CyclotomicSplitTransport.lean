import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerScaling
import IPRADerivations.Foundations.SignedActionMultiple

/-! # Scaling and congruence of the cyclotomic split test

The return exponent can change when the column and modulus are scaled
by H. Use saturation for the power test, and linearity for the different.
At a fixed modulus both tests depend only on the residue of the column. -/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open GaussianSignedAction (row)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (principal_multiple principal_mod)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (return_multiple returnExponent power_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_multiple (f g r s : ZB) (k T H K x y : PTm n) (η : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.multiple f r (rank k) x y (ZT.ofNat H))
    (hi : Γ ⊢[PRAAx] ZB.multiple g s (rank k) x y (ZT.ofNat H)) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T (H*K) x η))
      (le one (splitBit r s k T K y η)) := by
  refine (split_iff f g k T _ x η (Common.one_le_mul _ _ hh hk)).iffTrans
    (Prf.iffTrans (.iffAnd (return_multiple f g r s T H K _ x y η hh hk hr hi) ?_)
      (split_iff r s k T K y η hk).iffSymm)
  exact principal_multiple _ _ _ _ _ _ η H K (rank k) _ _ hh hk
    (ZB.action_multiple row f r _ _ (differentMatrix k) x y _ hr)
    (ZB.action_multiple row g s _ _ (differentMatrix k) x y _ hi)

theorem split_mod (f g r s : ZB) (k T K x y : PTm n) (η : QT n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.sameMod f r (rank k) x y K)
    (hi : Γ ⊢[PRAAx] ZB.sameMod g s (rank k) x y K) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T K x η))
      (le one (splitBit r s k T K y η)) := by
  refine (split_iff f g k T K x η hk).iffTrans
    (Prf.iffTrans (.iffAnd ?_ ?_) (split_iff r s k T K y η hk).iffSymm)
  · have p := power_mod f g r s T (returnExponent T K) _ x y K hk hr hi
    exact principal_mod _ _ _ _ _ _ η K _ _ _ hk p.andE₁ p.andE₂
  · exact principal_mod _ _ _ _ _ _ η K (rank k) _ _ hk
      (ZB.action_vector_mod row f r _ _ (differentMatrix k) x y K hk hr)
      (ZB.action_vector_mod row g s _ _ (differentMatrix k) x y K hk hi)

#print axioms split_multiple
#print axioms split_mod

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
