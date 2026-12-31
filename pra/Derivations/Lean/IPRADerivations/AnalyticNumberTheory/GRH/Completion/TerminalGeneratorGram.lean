import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorClass

/-! A uniform entry error on the filled class rows gives a squared
length error for each new column and a single determinant error for
the selected prefix. The latter uses no pivot lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances rowDistances)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_bound point_distance point_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den norm_from_distance_same)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natural_point_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminantVariation (determinant_distance)
open RationalGaussianEmbedding (embed)
open TerminalGeneratorFilling (rect at_cell)
open TerminalGeneratorProjection (approx error transport accumulate multiply)
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram weightedAdjoint weighted_adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def diagonalCost (b E B : PTm n) := b*error E E B B
def radius (b E B : PTm n) := diagonalCost b E B + b*(B*B)
def selectedCost (b r E B : PTm n) := sensitivity r (radius b E B) * diagonalCost b E B
def gram (A b r : PTm n) := weightedGram w A b r zero
def volume (A b r : PTm n) := determinantValue w A b r zero
def squared (A b i : PTm n) := diagonalValue w A b zero i

ipra_subst diagonalCost
ipra_subst radius
ipra_subst selectedCost
ipra_subst gram
ipra_subst volume
ipra_subst squared

theorem adjoint (A b r i t : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w A b r zero) i t ≐ point (cell A t i) := by
  have e := weighted_adjoint_at w A b r zero hi ht
  simp only [inst2,PTm.subst_succ,PTm.subst_zero] at e
  exact e.eqTrans ((qmul_congr natural_point_one (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (point_canonical _))))

theorem conjugate {x y E B R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] approx x y E B R) :
    Γ ⊢[PRAAx] approx (point x) (point y) E B R :=
  .andI (point_distance _ _ _ _ hR h.andE₁) (point_bound _ _ _ (le_refl one) h.andE₂)

theorem gram_entry (A C b k r E B R i j : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] rect A C b k E B R) (hr : Γ ⊢[PRAAx] le r k)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] approx (cell (gram A b r) i j) (cell (gram C b r) i j)
      (diagonalCost b E B) (b*(B*B)) R := by
  refine transport (right_map_cell (weightedAdjoint w A b r zero) A r b r i j hi hj)
    (right_map_cell (weightedAdjoint w C b r zero) C r b r i j hi hj) ?_
  unfold scalarDot diagonalCost
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [ht] with [hR,h,hr,hi,hj]
  ipra_scope t sh Δ shifting [A,C,b,r,i]
  have a := transport (adjoint A' b' r' i' t hi ht) (adjoint C' b' r' i' t hi ht)
    (conjugate hR (at_cell h ht (le_trans hi hr)))
  exact transport (scalar_body_at _ _ _ _ _) (scalar_body_at _ _ _ _ _)
    (multiply hR a (at_cell h ht (le_trans hj hr)))

theorem diagonal (A C b k E B R i : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] rect A C b k E B R) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] distanceBounded (embed (squared A b i)) (embed (squared C b i)) (diagonalCost b E B) R :=
  distance_congr (weighted_gram_diagonal_value w A b k zero i hi)
    (weighted_gram_diagonal_value w C b k zero i hi) (.eqRefl _) (.eqRefl _)
    (gram_entry A C b k k E B R i i hR h (le_refl k) hi hi).andE₁

theorem selected (A C b k r E B R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hR : Γ ⊢[PRAAx] le one R) (h : Γ ⊢[PRAAx] rect A C b k E B R) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] distanceBounded (embed (volume A b r)) (embed (volume C b r)) (selectedCost b r E B) R := by
  refine distance_congr (weighted_gram_real_nonnegative w A b r zero hb).andE₁
    (weighted_gram_real_nonnegative w C b r zero hb).andE₁ (.eqRefl _) (.eqRefl _)
    (determinant_distance (gram A b r) (gram C b r) r (radius b E B) (diagonalCost b E B) R hR ?_ ?_ ?_)
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] with [hR,h,hr]
    have e := gram_entry _ _ _ _ _ _ _ _ _ _ hR h hr hi hj
    exact norm_from_distance_same (le_refl one)
      (distance_radius_mono_den (le_refl one) hR e.andE₁) e.andE₂
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] with [hR,h,hr]
    exact bounded_radius_mono_one (le_add_left _ _) (gram_entry _ _ _ _ _ _ _ _ _ _ hR h hr hi hj).andE₂
  · unfold entryDistances rowDistances
    ipra_enter [hi,hj] with [hR,h,hr]
    exact (gram_entry _ _ _ _ _ _ _ _ _ _ hR h hr hi hj).andE₁

#print axioms gram_entry
#print axioms diagonal
#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorGram
