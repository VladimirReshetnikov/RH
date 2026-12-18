import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight

/-! # The primary weight is unchanged by any packed change of basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K L A d H : PTm n}

theorem primary_conjugation (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (b : Γ ⊢[PRAAx] basisChange p N K L) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H (conjugate p N K L A)) (primaryValue p N d H A) := by
  have u := basisChange_reverse (base h) b
  have w := conjugate_count d (companionMatrix p d H) A (base h) b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂ u
  have e := homDimension_eq h (w.eqTrans (homCount_dimension _ _ h))
  have r := conjugate_support N d (companionMatrix p d H) A (base h) b.andE₂.andE₂ u
  unfold primaryValue primarySupport
  ipra_rw [e,r] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,subst_alternatingProduct]
  exact ZT.derive rfl

#print axioms primary_conjugation

end LeanProofs.IPRA.Algebra.FiniteFields
