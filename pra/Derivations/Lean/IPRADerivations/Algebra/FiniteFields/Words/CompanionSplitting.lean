import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovSplit

/-! # Splitting a new companion intertwiner from a separating row

The scalar to invert is the pullback of the row along the new map.
All earlier pullbacks vanish, so the same normalized orbit kills the
whole preceding list. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H t T k w u V : PTm n} {U : PTm 2}

def companionSplitter (p d H t T V u : PTm n) :=
  normalizedOrbit p d t T (inst2 inverseMatrix (pullRow p t d V u) (fieldData p d H)) u

ipra_subst companionSplitter [subst_normalizedOrbit,subst_inst2,subst_pullRow,subst_fieldData]

theorem companion_splitter_lt (t T V u : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (companionSplitter p d H t T V u) (size p d t) :=
  mul_lt _ _ _ _ _ (pos h)

theorem companion_split (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] homGenerators U p d t k T (companionMatrix p d H) w)
    (hv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V (companionMatrix p d H))
    (hu : Γ ⊢[PRAAx] separatingRow U p d t k w V u) :
    Γ ⊢[PRAAx] killsEarlier U p d t k w (companionSplitter p d H t T V u) ⋏
      mul p d t d (companionSplitter p d H t T V u) V ≐ unit p d := by
  refine normalizedOrbit_split (pos h) (field_chart h) hu.andE₁ hg hu.andE₂.andE₁ hv ?_
  exact (mul_eq _ _ _ _ (inverseMatrix_at _ _ _ _) (scalarMatrix_at _ _ _ _)).eqTrans
    (matrix_left_inverse h (.andI (pullRow_lt _ _ _ _ (pos h)) hu.andE₂.andE₂))

theorem companion_splits_next (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] homGenerators U p d t k T (companionMatrix p d H) w)
    (hv : Γ ⊢[PRAAx] mul p t t d T (inst2 U k w) ≐ mul p t d d (inst2 U k w) (companionMatrix p d H))
    (hu : Γ ⊢[PRAAx] separatingRow U p d t k w (inst2 U k w) u) :
    Γ ⊢[PRAAx] splitsNext U p d t k w (companionSplitter p d H t T (inst2 U k w) u) :=
  companion_split h hg hv hu

#print axioms companion_split
#print axioms companion_splits_next

end LeanProofs.IPRA.Algebra.FiniteFields
