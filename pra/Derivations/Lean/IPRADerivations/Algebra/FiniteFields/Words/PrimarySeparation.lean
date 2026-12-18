import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight
import IPRADerivations.Algebra.FiniteFields.Words.CompanionRelation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionSeparation

/-! # A nonempty matrix belongs to at most one primary support

A positive incoming multiplicity provides a split invariant copy of
the companion. The Sylvester equation then gives a nonzero map back
to it. Two support tests therefore force maps between the companions
in both directions. Their degrees agree by the dimension bound, and
their lower words agree by recovering the last companion row. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d e H K N M t T : PTm n}

theorem degree_le_of_multiplicity (h : Γ ⊢[PRAAx] valid p d H)
    (a : Γ ⊢[PRAAx] le one (homDimension p t d T H)) :
    Γ ⊢[PRAAx] le d t :=
  le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left d a))
    (homDimension_bound _ _ h)

theorem degree_le_of_maps (h : Γ ⊢[PRAAx] valid p d H)
    (a : Γ ⊢[PRAAx] neg (homCount p t d T (companionMatrix p d H) ≐ one)) :
    Γ ⊢[PRAAx] le d t := by
  refine degree_le_of_multiplicity (T := T) h (homDimension_positive h ?_)
  ipra_cases (lt_or_le one (homCount p t d T (companionMatrix p d H))) as [yes,no] with [h,a]
  · exact yes
  exact .botE _ (a.impE (le_antisymm no (homCount_positive _ _ _ _ (pos h))))

theorem companion_return (h : Γ ⊢[PRAAx] valid p d H)
    (a : Γ ⊢[PRAAx] le one (homDimension p t d T H)) :
    Γ ⊢[PRAAx] neg (homCount p d t (companionMatrix p d H) T ≐ one) := by
  have b := companion_basis t T h
  exact split_intertwiner_return (base h) h.andE₂.andE₁ (matrix_lt _ h)
    (homGenerators_at b.andE₁ (show Γ ⊢[PRAAx] lt zero _ from a))
    (splitMaps_at b.andE₂.andE₁ (show Γ ⊢[PRAAx] lt zero _ from a)).andE₂

theorem primary_maps (h : Γ ⊢[PRAAx] valid p d H)
    (ht : Γ ⊢[PRAAx] le one t) (hn : Γ ⊢[PRAAx] le t N) (hm : Γ ⊢[PRAAx] le t M)
    (ha : Γ ⊢[PRAAx] lt T (size p t t))
    (x : Γ ⊢[PRAAx] primarySupport p N t d H T ≐ one)
    (y : Γ ⊢[PRAAx] primarySupport p M t e K T ≐ one) :
    Γ ⊢[PRAAx] neg (homCount p d e (companionMatrix p d H) (companionMatrix p e K) ≐ one) := by
  have a := primary_dimension h ht hn ha x
  have b := le_trans (degree_le_of_multiplicity h a) hm
  exact .impI ((companion_return h a).wk.impE (homSupport_at y.wk b.wk (matrix_lt _ h.wk) .hyp0))

theorem primary_overlap (h : Γ ⊢[PRAAx] valid p d H) (k : Γ ⊢[PRAAx] valid p e K)
    (ht : Γ ⊢[PRAAx] le one t) (hn : Γ ⊢[PRAAx] le t N) (hm : Γ ⊢[PRAAx] le t M)
    (ha : Γ ⊢[PRAAx] lt T (size p t t))
    (x : Γ ⊢[PRAAx] primarySupport p N t d H T ≐ one)
    (y : Γ ⊢[PRAAx] primarySupport p M t e K T ≐ one) :
    Γ ⊢[PRAAx] (d ≐ e) ⋏ (H ≐ K) := by
  have a := primary_maps h ht hn hm ha x y
  have b := primary_maps k ht hm hn ha y x
  have r := le_antisymm (degree_le_of_maps h b) (degree_le_of_maps k a)
  refine .andI r ?_
  ipra_rw [r.eqSymm] at k using [subst_valid]
  ipra_rw [r.eqSymm] at a using [subst_homCount,subst_companionMatrix]
  exact companion_injective h k (companion_eq_of_maps (base h) h.andE₂.andE₁
    (matrix_lt _ h) (matrix_lt _ k) (companion_matrix h) (field_chart k) (field_units k) a)

#print axioms companion_return
#print axioms primary_overlap

end LeanProofs.IPRA.Algebra.FiniteFields
