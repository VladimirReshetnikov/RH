import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalIndex

/-! # Spanning matrices for a retracted selection

Choose columns of a list L and remove a summand U from each.
If U lies in the span of L and the selected columns generate the
projection, adjoining U to them recovers the full rational span. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_hcat_vcat matAdd_congr_matEq matAdd_comm)
open RationalCommonIndex (frameIndex)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalIntegralProjection (rank selected rank_le)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matMul_sub_right matSub_congr_matEq
  matAdd_sub_cancel subst_matSub)
open RationalMetricGraph (identity_column_index)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L U R Q S Z d m k p : PTm n}

theorem project_at {T t : PTm n} (L m : PTm n) (size : Γ ⊢[PRAAx] rank T d t ≐ k) :
    Γ ⊢[PRAAx] projectAway L T d m t ≐ removeColumns L (basis T d t) (reader T d t) d m k := by
  unfold projectAway removeColumns
  ipra_rw [size] using [subst_matSub,subst_matMul]

theorem kernel_at {T t : PTm n} (size : Γ ⊢[PRAAx] rank T d t ≐ k)
    (eq : Γ ⊢[PRAAx] matEq (matMul L Q d m t) T d t) :
    Γ ⊢[PRAAx] matEq (matMul (removeColumns L (basis T d t) (reader T d t) d m k)
      Q d m t) (zeroMat d t) d t := by
  have ker := project_kernel eq
  ipra_rw [project_at L m size] at ker using [subst_matEq,subst_matMul]
  exact ker

theorem full_index_congr (il : Γ ⊢[PRAAx] integerRect L d m)
    (iu : Γ ⊢[PRAAx] integerRect U d m) (eq : Γ ⊢[PRAAx] matEq L U d m)
    (full : Γ ⊢[PRAAx] rank U d m ≐ m) :
    Γ ⊢[PRAAx] rank L d m ≐ m ⋏ frameIndex L d m ≐ frameIndex U d m := by
  have lo := rank_le (matEq_trans (selected (Γ := Γ) L d m).andE₂.andE₂.andE₂ eq)
  have size := le_antisymm (rank_le (matMul_id_right L d m)) (le_congr full (.eqRefl _) lo)
  have same := index_of_selection il size iu (integer_identity m) full
    (matEq_trans eq (matEq_symm (matMul_id_right U d m)))
  exact .andI size (same.eqTrans ((congrMul (.eqRefl _) (identity_column_index full)).eqTrans
    (Common.mul_one_right _)))

theorem remove_mul (L U R S d m k p : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (removeColumns L U R d m k) S d m p)
      (removeColumns (matMul L S d m p) U R d p k) d p :=
  matEq_trans (matMul_sub_left _ _ _ d m p) (matSub_congr_matEq (matEq_refl _ _ _)
    (matEq_trans (matMul_assoc U _ S d k m p)
      (matMul_congr_right U d k p (matMul_assoc R L S k d m p))))

def selectedLift (L R Q S d m k p : PTm n) :=
  hcatMat Q (removeColumns S Q (matMul R L k d m) m p k) m k p

def selectedBack (L R Z d m k p : PTm n) :=
  vcatMat (matMul R L k d m) Z k p m

theorem removal_span (lift : Γ ⊢[PRAAx] matEq (matMul L Q d m k) U d k)
    (span : Γ ⊢[PRAAx] matEq (matMul (matMul (removeColumns L U R d m k) S d m p)
      Z d p m) (removeColumns L U R d m k) d m) :
    let Y := hcatMat U (removeColumns (matMul L S d m p) U R d p k) d k p
    Γ ⊢[PRAAx] matEq (matMul L (selectedLift L R Q S d m k p) d m (k+p)) Y d (k+p) ⋏
      matEq (matMul Y (selectedBack L R Z d m k p) d (k+p) m) L d m := by
  intro Y
  have corr := matEq_trans (matEq_symm (matMul_assoc L Q (matMul (matMul R L k d m) S k m p) d m k p))
    (matEq_trans (matMul_congr_left _ _ _ _ lift) (matMul_congr_right U d k p (matMul_assoc R L S k d m p)))
  have cols := matEq_trans (matMul_sub_right L S _ d m p) (matSub_congr_matEq (matEq_refl _ _ _) corr)
  have back := matEq_trans (matMul_congr_left Z d p m (matEq_symm (remove_mul L U R S d m k p))) span
  exact .andI (matEq_trans (matMul_hcat_right L _ _ d m k p) (matEq_hcatMat lift cols))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ d k p m)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) back)
        (matEq_trans (matAdd_comm _ _ d m) (matAdd_sub_cancel _ _ d m))))

#print axioms project_at
#print axioms kernel_at
#print axioms full_index_congr
#print axioms remove_mul
#print axioms removal_span

end LeanProofs.IPRA.Analysis.RationalFrameIndex
