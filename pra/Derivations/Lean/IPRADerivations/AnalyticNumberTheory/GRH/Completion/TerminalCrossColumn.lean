import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossTest

/-! A uniform entry bound A/B on a polynomial column bounds its
squared norm by h·(A/B)² at that observation. The same bound covers
the conjugated and ordinary tables without any loss. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameBounds (U subst_U)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded squaredTolerance qnormSq qnormSq_canonical subst_squaredTolerance subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive subst_rationalLE)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalFiniteSum (sum_monotone sum_well_formed termwiseLE)
open RationalGaussianEmbedding (embed subst_embed)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalSumConstants (constantBody multiply_one_right sum_constant term_constant)
open TerminalCrossPolynomial (value subst_value)
open TerminalCrossStack (stack block at_stack identity)
open TerminalRowGramDiagonal (diagonalValue normBody norm_body_at)
open TerminalSourceShortNorm (sourceShortNorm source_short_norm_at)
open TerminalWeightedGramNamedCovolume (singleData subst_singleData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def entries (P d h i z A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ bounded
    (value (cell (Syn.shift P) (var 0) (Syn.shift i)) (Syn.shift d) (Syn.shift z))
    (Syn.shift A) (Syn.shift B))

def test (h A B t p y : PTm n) :=
  rationalLE (add (multiply (squaredTolerance A B) (fraction h one)) (fraction one (unit p)))
    (fstT (ap2 (expF constantF) p (singleData t (U constantF y) y)))

ipra_subst entries [subst_lt,subst_bounded,subst_value,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst test [subst_rationalLE,subst_add,subst_multiply,subst_squaredTolerance,subst_fraction,
  subst_unit,subst_singleData,subst_U]

theorem term (X i t A B : PTm n) (h : Γ ⊢[PRAAx] bounded (cell X t i) A B) :
    Γ ⊢[PRAAx] rationalLE (inst2 (normBody w) t (pairT X (pairT zero (pairT i i))))
      (squaredTolerance A B) := by
  have value := norm_body_at (Γ := Γ) w X zero i t
  simp only [inst2,PTm.subst_succ,PTm.subst_zero] at value
  have eq := value.eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_one_right _ (qnormSq_canonical _)))
  exact rationalLE_congr eq.eqSymm (.eqRefl _) h

theorem sum (X h i A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      bounded (cell (Syn.shift X) (var 0) (Syn.shift i)) (Syn.shift A) (Syn.shift B))) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w X h zero i)
      (multiply (squaredTolerance A B) (fraction h one)) := by
  have bound := sum_constant (Γ := Γ) h (squaredTolerance A B)
    (normalize_well_formed _ _ (positive_product _ _ hB hB))
  refine rationalLE_congr (.eqRefl _) bound
    (sum_monotone (normBody w) constantBody h (pairT X (pairT zero (pairT i i))) _ ?_)
  unfold termwiseLE
  ipra_enter [ht]
  rw [term_constant]
  exact term _ _ _ _ _ (rows.allOpen.wk.impE ht)

theorem cap (left : Bool) (P d h k i z A B : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hB : Γ ⊢[PRAAx] le one B)
    (cells : Γ ⊢[PRAAx] entries P d h i z A B) :
    Γ ⊢[PRAAx] rationalLE (fstT (embed (sourceShortNorm identity (block left P d h k z) h one one k i)))
      (multiply (squaredTolerance A B) (fraction h one)) := by
  let X := stack left P d h k z
  let norm := diagonalValue w X h zero i
  have read : Γ ⊢[PRAAx] sourceShortNorm identity (block left P d h k z) h one one k i ≐ norm := by
    refine (source_short_norm_at _ _ _ _ _ _ _ (le_refl one) hi).eqTrans ?_
    change Γ ⊢[PRAAx] diagonalValue w X (one*h) zero i ≐ diagonalValue w X h zero i
    ipra_congr (diagonalValue w (var 0) (var 1) zero (var 2) : PTm 3)
      with [.eqRefl X,one_mul h,.eqRefl i] using [TerminalRowGramDiagonal.subst_diagonalValue]
  have first : Γ ⊢[PRAAx] fstT (embed norm) ≐ norm :=
    (fst_pair _ _).eqTrans (normalize_fixed_point norm (sum_well_formed _ _ _))
  have eq := (congrFst (RationalGaussianEmbedding.embed_congr read)).eqTrans first
  refine rationalLE_congr eq.eqSymm (.eqRefl _) (sum X h i A B hB ?_)
  unfold X
  ipra_enter [ht] with [hi,hB] using [TerminalCrossStack.subst_stack]
  ipra_scope t sh Δ shifting [P,d,h,k,z,i]
  have b := cells.allOpen.wk.impE ht
  refine bound_congr (at_stack left P' d' h' k' z' t i' ht hi).eqSymm (.eqRefl _) (.eqRefl _) ?_
  cases left
  · exact b
  · exact point_bound _ _ _ hB b

theorem observed (left : Bool) (P d h k i z A B t p y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hB : Γ ⊢[PRAAx] le one B)
    (cells : Γ ⊢[PRAAx] entries P d h i z A B)
    (ht : Γ ⊢[PRAAx] test h A B t p y) :
    Γ ⊢[PRAAx] TerminalCrossTest.observed
      (embed (sourceShortNorm identity (block left P d h k z) h one one k i)) t y p :=
  transitive (add_monotone _ _ _ _ (cap left P d h k i z A B hi hB cells) (reflexive _)) ht

#print axioms cap
#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossColumn
