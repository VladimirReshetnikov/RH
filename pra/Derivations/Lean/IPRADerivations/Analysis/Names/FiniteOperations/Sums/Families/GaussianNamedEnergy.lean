import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamily
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder

/-! # Energy of a finite family of complex names

Sum the actual squared moduli using the common clock of the finite
sum. The norm computation itself uses the multiplication clock for
each coordinate. All observations are nonnegative, including those
of the empty sum, even before imposing regularity on the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedEnergy

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialRealPart (squareF squareData square_regular square_sample_positive)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteSumFamily (body data term_at)
open GaussianNamedPositiveExponentialOrder (positiveSamples)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_congr positive_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameF (f : PR 2) (t : PTm 2) :=
  GaussianNamedFiniteSumFamily.nameF (squareF f) (squareData f t)

theorem square_data (f : PR 2) (t : PTm 2) (i x : PTm n) :
    inst2 (squareData f t) i x = squareData f (inst2 t i x) := by
  simp only [inst2,GaussianExponentialRealPart.subst_squareData]

theorem regular (f : PR 2) (t : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] pointCN (nameF f t) (data N x) := by
  refine GaussianNamedFiniteSumFamily.regular _ _ _ _ ?_
  ipra_enter [hi] with [h]
  rw [square_data]
  exact square_regular f _ (regular_at _ _ _ _ _ h hi)

theorem term_at_square (f : PR 2) (t : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body (squareF f) (squareData f t)) i (pairT p x) ≐
      ap2 (squareF f) p (squareData f (inst2 t i x)) := by
  have e := term_at (Γ := Γ) (squareF f) (squareData f t) i p x
  rw [square_data] at e
  exact e

theorem terms_positive (f : PR 2) (t : PTm 2) (p N x : PTm n) :
    Γ ⊢[PRAAx] positiveTerms (body (squareF f) (squareData f t)) N (pairT p x) := by
  ipra_enter [_hi] using [subst_pairT]
  exact positive_congr (term_at_square _ _ _ _ _).eqSymm (square_sample_positive _ _ _)

theorem sample_positive (f : PR 2) (t : PTm 2) (p N x : PTm n) :
    Γ ⊢[PRAAx] positive (ap2 (nameF f t) p (data N x)) := by
  exact positive_congr (GaussianNamedFiniteSumFamily.sample_at (squareF f) (squareData f t) p N x).eqSymm
    (positive_sum _ _ _ (terms_positive _ _ _ _ _))

theorem nonnegative (f : PR 2) (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] positiveSamples (nameF f t) (data N x) := by
  refine .allI ?_
  simpa only [Syn.shift,GaussianNamedFiniteSumFamily.subst_data] using sample_positive
    (Γ := Γ.map Fm.shift) f t (var 0) (Syn.shift N) (Syn.shift x)

#print axioms square_data
#print axioms regular
#print axioms term_at_square
#print axioms terms_positive
#print axioms sample_positive
#print axioms nonnegative

end LeanProofs.IPRA.Analysis.GaussianNamedEnergy
