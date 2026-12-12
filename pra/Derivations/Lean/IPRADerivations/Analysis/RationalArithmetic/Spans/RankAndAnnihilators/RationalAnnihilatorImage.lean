import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalAnnihilatorLeading
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! Embed the actual rational annihilator, including its leading
entry and trailing zeros. A common linear map on all columns keeps
the resulting relation. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorImage

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (rowDot dotData dot_body_at nullRows)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open RationalAnnihilatorLeading (after_free wide)
open RationalGaussianEmbedding (embed embed_congr embed_multiply embed_zero embed_one)
open RationalOriginalAnnihilator (free vector)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embed_dot (A R N v i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] embed (RationalOriginalAnnihilator.rowDot A N v i) ≐
      rowDot (matrix A R N) N (coefficients v N) i := by
  refine (RationalGaussianRealPart.embed_sum RationalOriginalAnnihilator.dotBody N (dotData A v i)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ ?_)
  ipra_enter [hj] with [hi] using [RationalGaussianRealPart.embedBody,RationalFiniteSum.term,inst2]
  exact ((embed_congr (RationalOriginalAnnihilator.dot_body_at _ _ _ (var 0))).eqTrans
    ((embed_multiply _ _).eqTrans (qmul_commutative _ _))).eqTrans
    ((dot_body_at _ _ _ (var 0)).eqTrans
      (qmul_congr (matrix_lookup _ _ _ _ _ hi hj) (coefficient_lookup _ _ _ hj))).eqSymm

theorem embed_null (A R N v : PTm n) (h : Γ ⊢[PRAAx] RationalOriginalAnnihilator.nullRows A R N v) :
    Γ ⊢[PRAAx] nullRows (matrix A R N) R N (coefficients v N) := by
  unfold nullRows
  ipra_enter [hi]
  have hit := h.allOpen.wk.impE hi
  exact (embed_dot _ _ _ _ _ hi).eqSymm.eqTrans ((embed_congr hit).eqTrans embed_zero)

def weights (A m : PTm n) := coefficients (vector A m (succ m)) (succ m)
def degree (A m : PTm n) := free A m (succ m)

ipra_subst weights
ipra_subst degree

theorem degree_bound (A m : PTm n) : Γ ⊢[PRAAx] le (degree A m) m :=
  Order.le_of_lt_succ (wide A m).andE₂.andE₁

theorem leading (A m : PTm n) :
    Γ ⊢[PRAAx] entry (weights A m) (degree A m) ≐ qone := by
  have info := (wide (Γ := Γ) A m).andE₂
  exact (coefficient_lookup _ _ _ info.andE₁).eqTrans ((embed_congr info.andE₂.andE₁).eqTrans embed_one)

theorem trailing (A m j : PTm n)
    (hd : Γ ⊢[PRAAx] lt (degree A m) j) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] entry (weights A m) j ≐ qzero :=
  (coefficient_lookup _ _ _ hj).eqTrans ((embed_congr (after_free _ _ _ _ hd hj)).eqTrans embed_zero)

theorem image (A B m R : PTm n) :
    Γ ⊢[PRAAx] nullRows (rightMap B (matrix A m (succ m)) R m (succ m)) R (succ m) (weights A m) :=
  left_map_preserves_null _ _ _ _ _ _ (embed_null _ _ _ _ (wide A m).andE₂.andE₂.andE₂)

#print axioms image
#print axioms leading
#print axioms trailing

end LeanProofs.IPRA.Analysis.RationalAnnihilatorImage
