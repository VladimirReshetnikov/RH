import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithTriangularProjection
import IPRADerivations.Foundations.RuntimePermutationWords

/-! Enumerate the original addresses emitted by the actual Smith steps
as a checked runtime permutation in their original pivot order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutation

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (range distinct distinctFrom tuple encode horizon permutationBit checker_reflection encoded_tuple encode_bound encode_decode digit)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithBasisPrefix (subst_smithBasisPivotColumn)
open HeckeColengthSmithColumnHistory (smith_emitted_columns_distinct)
open HeckeColengthSmithElimination (subst_smithElimination)
open HeckeColengthSmithSourceColumns (smithEmittedColumn subst_smithColumnPrefix)
open HeckeColengthSmithTriangularProjection (smith_emitted_column_original_bound)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

ipra_subst smithEmittedColumn [subst_entry, subst_smithColumnPrefix, subst_smithBasisPivotColumn, subst_smithElimination]

private def data (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst data [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (data P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def emitsBody : PTm 2 :=
  let x := var 1
  smithEmittedColumn (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (field x 6) (var 0)

/-- The literal sequence of emitted original column addresses. -/
def smithEmittedColumnWord (P C p H A n U : PTm k) : PTm k :=
  sequence emitsBody n (data P C p H A n U)
ipra_subst smithEmittedColumnWord [subst_sequence, subst_data]

theorem smith_emitted_column_word_at (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (smithEmittedColumnWord P C p H A n U) i ≐ smithEmittedColumn P C p H A n U i := by
  refine (sequence_decode emitsBody hi).eqTrans ?_
  simp only [emitsBody, inst2, subst_smithEmittedColumn, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (smithEmittedColumn (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i]

/-- The actual pivot order is a runtime tuple of original indices. -/
theorem smith_emitted_column_tuple (P C p H A n U : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) :
    Γ ⊢[PRAAx] tuple (smithEmittedColumnWord P C p H A n U) n := by
  refine .andI (sequence_length emitsBody n (data P C p H A n U)) (.andI ?_ ?_)
  · ipra_enter [live] with [hd] using [width]
    exact lt_congr (smith_emitted_column_word_at _ _ _ _ _ _ _ (var 0) live).eqSymm (.eqRefl _)
      (smith_emitted_column_original_bound _ _ _ _ _ _ _ (var 0) hd live)
  · ipra_enter [live, order] with [hd] using [width]
    exact .impI ((smith_emitted_columns_distinct _ _ _ _ _ _ _ (var 0) (var 1) hd order live).wk.impE
      ((smith_emitted_column_word_at _ _ _ _ _ _ _ (var 0) (lt_of_lt_of_le order (le_of_lt live))).wk.eqSymm.eqTrans
        (Prf.hyp0.eqSymm.eqTrans (smith_emitted_column_word_at _ _ _ _ _ _ _ (var 1) live).wk)))

/-- Encode the literal pivot order in the existing permutation codec. -/
def smithColumnPermutationCode (P C p H A n U : PTm k) : PTm k :=
  encode (smithEmittedColumnWord P C p H A n U) n

theorem smith_column_permutation_code (P C p H A n U : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) :
    Γ ⊢[PRAAx] lt (smithColumnPermutationCode P C p H A n U) (horizon n) ⋏
      permutationBit n (smithColumnPermutationCode P C p H A n U) ≐ one := by
  let w := smithEmittedColumnWord P C p H A n U
  have pack := smith_emitted_column_tuple P C p H A n U hd
  exact .andI (encode_bound w n pack.andE₂.andE₁)
    ((checker_reflection n (encode w n)).iffMpr (encoded_tuple w n pack))

theorem smith_column_permutation_digit (P C p H A n U i : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] digit n (smithColumnPermutationCode P C p H A n U) i ≐ smithEmittedColumn P C p H A n U i := by
  have pack := smith_emitted_column_tuple P C p H A n U hd
  exact (encode_decode (smithEmittedColumnWord P C p H A n U) n i pack.andE₂.andE₁ hi).eqTrans
    (smith_emitted_column_word_at P C p H A n U i hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutation
