import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingDilation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector

/-! # The Ramanujan projector as a unit-invariant idempotent

Permuting the coordinates by a unit fixes the packed projector.
Its class in the cyclic ring is therefore fixed by each unit dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open CyclicRing (dilation ofVector of_dilate of_product of_congr)
open private dilateBody from IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
open private rationalProjectorBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u : PTm n}

theorem dilate_rationalProjector (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    Γ ⊢[PRAAx] dilate N u (rationalProjector N) ≐ rationalProjector N := by
  refine packed_vectors_eq_of_entries N _ _ ⟨dilateBody,_,rfl⟩ ⟨rationalProjectorBody,_,rfl⟩ ?_
  ipra_bind i hi with [hu] shifting [N,u] using [subst_dilate,subst_rationalProjector,↓Gcd.subst_gcd]
  exact (dilate_at u' (rationalProjector N') hi).eqTrans
    (rationalProjector_unit_at hi (Gcd.coprime_symm hu))

theorem dilation_rationalProjector (hn : Γ ⊢[PRAAx] le two N) (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    dilation hn hu (ofVector Γ N (rationalProjector N)) = ofVector Γ N (rationalProjector N) :=
  (of_dilate (rationalProjector N) hn hu).symm.trans (of_congr Γ N (dilate_rationalProjector hu))

theorem of_rationalProjector_idempotent (Γ : List (Fm PTm n)) (N : PTm n) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (rationalProjector N) =
      ofVector Γ N (rationalProjector N) :=
  (of_product Γ N (rationalProjector N) (rationalProjector N)).symm.trans
    (of_congr Γ N (rationalProjector_idempotent N))

#print axioms dilate_rationalProjector
#print axioms dilation_rationalProjector
#print axioms of_rationalProjector_idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
