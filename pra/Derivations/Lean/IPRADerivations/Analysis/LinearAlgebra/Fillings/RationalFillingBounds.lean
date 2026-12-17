import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct

/-! Entry bounds for the rational action from the original rational
tables, measured using the same embedding as the Gram estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open GaussianFillingAction (operator subst_operator realInputs subst_realInputs operator_real
  identities subst_identities composition subst_composition composeAt composition_at operator_inverse)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse
  left_inverse embedded_identity)
open RationalGaussianProduct (matrix_real project subst_project embeds embed_project project_full)
open TerminalRealPivotRows (subst_realMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds subst_entryBounds)
open GaussianFillingAction (heightSum subst_heightSum dimensions subst_dimensions
  entriesBounded subst_entriesBounded operator_bound)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalEmbeddedLength (entries subst_entries entries_at column)
open RationalGaussianEmbedding (subst_embed)
open RationalGaussianProduct (at_cell)

def small (D A d J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    entries (entry (Syn.shift A) (var 0)) (size (Syn.shift D) (var 0))
      (size (Syn.shift D) (var 0)) (Syn.shift J))

ipra_subst small [Syn.shift_subst,Syn.subst_shift,subst_entries,subst_entry,subst_size]

theorem small_at {D A d J k : PTm n} (h : Γ ⊢[PRAAx] small D A d J)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entries (entry A k) (size D k) (size D k) J := by
  ipra_elim h at k with [hk] using [small,subst_entries,subst_entry,subst_size]

theorem matrix_bounds {A m J : PTm n} (h : Γ ⊢[PRAAx] entries A m m J) :
    Γ ⊢[PRAAx] entryBounds (matrix A m m) m J := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [h] using [subst_entries,subst_bounded,subst_cell,subst_matrix]
  exact bound_congr (matrix_lookup _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) (entries_at h hi hj)

theorem lift_bounds {D A d J : PTm n} (h : Γ ⊢[PRAAx] small D A d J) :
    Γ ⊢[PRAAx] entriesBounded D (lift D A d) d J := by
  unfold entriesBounded
  ipra_enter [hk] with [h] using [subst_small,subst_entryBounds,subst_dimension,subst_entry,subst_lift]
  ipra_rw [lift_at (Syn.shift D) (Syn.shift A) hk]
  exact matrix_bounds (small_at h hk)

theorem action_bounds (D A d M J : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hm : Γ ⊢[PRAAx] dimensions D d M) (h : Γ ⊢[PRAAx] small D A d J) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] entries (action D A d) b b (pw (M * J) (heightSum D d)) := by
  dsimp only
  unfold entries column
  ipra_enter [hj,hi] with [hd,hm,h] using [subst_fillingValid,subst_dimensions,subst_small,
    subst_action,subst_retainedFillingCount,subst_heightSum,subst_cell,subst_embed,subst_bounded]
  ipra_scope [j,i] sh Δ shifting [D,A,d]
  exact bound_congr (at_cell (action_embeds D' A' d' hd) hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (operator_bound _ _ _ _ _ hd hm (lift_bounds h) hi hj)

#print axioms lift_bounds
#print axioms action_bounds

end LeanProofs.IPRA.Analysis.RationalFillingAction
