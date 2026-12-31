import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Column energy from a uniform entry bound

For the unit metric a column of height h with entries in the closed
disc of radius A/B has squared norm at most h·(A/B)². -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.GaussianColumnEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal
  (diagonalValue normBody norm_body_at)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded squaredTolerance qnormSq_canonical)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum_monotone termwiseLE)
open RationalNormalForm (normalize_well_formed)
open RationalSumConstants (constantBody multiply_one_right sum_constant term_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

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

theorem natural (X h i A : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      bounded (cell (Syn.shift X) (var 0) (Syn.shift i)) (Syn.shift A) one)) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w X h zero i) (RationalSignedInteger.natCode (h*(A*A))) := by
  have tol : Γ ⊢[PRAAx] squaredTolerance A one ≐ RationalSignedInteger.natCode (A*A) := by
    unfold squaredTolerance RationalSignedInteger.natCode
    ipra_rw [one_mul one] using [RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]
  have eq := (multiply_commutative (Γ := Γ) (squaredTolerance A one) (fraction h one)).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) tol).eqTrans (RationalSignedInteger.natCode_multiply h (A*A)))
  exact rationalLE_congr (.eqRefl _) eq (sum X h i A one (le_refl one) (by
    simpa only [Syn.shift,PTm.subst_succ,PTm.subst_zero] using rows))

#print axioms natural
#print axioms term
#print axioms sum

end LeanProofs.IPRA.Analysis.GaussianColumnEnergy
