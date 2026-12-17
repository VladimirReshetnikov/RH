import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIndexProduct

/-! # A split integral map reads the column index

If T = R P has an integral right inverse, its height bounds the
rank of P from below. At equality it can replace the computed
coordinate map of P for every integral column selection. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalIntegralBlocks (integerRect integer_mul inversePair)
open RationalIntegralPlane (pair_magnitude)
open RationalIntegralProjection (rank sectionOf selected rank_le surjective projection)
open RationalMatrixAlgebra
open RationalMetricGraph (columnIndex)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P T R S Q d u a : PTm n}

theorem read_projection {C H r : PTm n} (proj : Γ ⊢[PRAAx] projection P C H d u r)
    (read : Γ ⊢[PRAAx] matEq (matMul R P a d u) T a u) :
    Γ ⊢[PRAAx] matEq (matMul (matMul T H a u r) C a r u) T a u := by
  have recov := matEq_trans (matMul_congr_left C a r u
      (matEq_trans (matMul_congr_left H a u r (matEq_symm read)) (matMul_assoc R P H a d u r)))
    (matMul_assoc R _ C a d r u)
  exact matEq_trans recov (matEq_trans (matMul_congr_right R a d u proj.andE₂.andE₂.andE₂) read)

theorem reader_bound (read : Γ ⊢[PRAAx] matEq (matMul R P a d u) T a u)
    (split : Γ ⊢[PRAAx] matEq (matMul T S a u a) (identityMat a) a a) :
    Γ ⊢[PRAAx] le a (rank P d u) :=
  le_congr (surjective split).andE₁ (.eqRefl _) (rank_le (read_projection (selected P d u) read))

theorem rank_of_reader (upper : Γ ⊢[PRAAx] le (rank P d u) a)
    (read : Γ ⊢[PRAAx] matEq (matMul R P a d u) T a u)
    (split : Γ ⊢[PRAAx] matEq (matMul T S a u a) (identityMat a) a a) :
    Γ ⊢[PRAAx] rank P d u ≐ a :=
  le_antisymm upper (reader_bound read split)

theorem selected_at (size : Γ ⊢[PRAAx] rank P d u ≐ a) :
    Γ ⊢[PRAAx] projection P (RationalIntegralProjection.map P d u) (sectionOf P d u) d u a := by
  have proj := selected (Γ := Γ) P d u
  unfold projection at proj
  ipra_rw [size] at proj using [RationalIntegralBlocks.subst_integerRect,subst_matEq,
    subst_matMul,subst_identityMat]
  exact proj

theorem column_index_read (it : Γ ⊢[PRAAx] integerRect T a u)
    (is' : Γ ⊢[PRAAx] integerRect S u a) (iq : Γ ⊢[PRAAx] integerRect Q u a)
    (upper : Γ ⊢[PRAAx] le (rank P d u) a)
    (read : Γ ⊢[PRAAx] matEq (matMul R P a d u) T a u)
    (split : Γ ⊢[PRAAx] matEq (matMul T S a u a) (identityMat a) a a) :
    Γ ⊢[PRAAx] columnIndex P Q d u a ≐ magnitude (determinant (matMul T Q a u a) a) := by
  let C := RationalIntegralProjection.map P d u
  let E := matMul T (sectionOf P d u) a u a
  have proj := selected_at (rank_of_reader upper read split)
  have eq := read_projection proj read
  have unit : Γ ⊢[PRAAx] inversePair E (matMul C S a u a) a :=
    .andI (integer_mul it proj.andE₂.andE₁) (.andI (integer_mul proj.andE₁ is')
      (matEq_trans (matEq_symm (matMul_assoc E C S a a u a))
        (matEq_trans (matMul_congr_left S _ _ _ eq) split)))
  have prod := integer_product unit.andE₁ (integer_mul proj.andE₁ iq) (integer_mul it iq)
    (matEq_trans (matEq_symm (matMul_assoc E C Q a a u a)) (matMul_congr_left Q _ _ _ eq))
  exact ((congrMul (pair_magnitude unit) (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans prod

#print axioms reader_bound
#print axioms rank_of_reader
#print axioms column_index_read

end LeanProofs.IPRA.Analysis.RationalFrameIndex
