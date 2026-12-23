import IPRADerivations.Algebra.FiniteAlgebra.ResidueFilteredSum
import IPRADerivations.Algebra.FiniteFields.Words.FieldImageCounts
import IPRADerivations.Algebra.FiniteFields.Words.FieldTransposeIncidence

/-! # Incidence sums over the fixed ambient image lists

The two lists depend only on the field and the dimensions. Input matrices
enter through the tests on their chosen representatives. Each successful
test contributes the same weighted residue vector. The target matrix is
transposed over the extension field before expansion in prime coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteAlgebra (sumHits subst_sumHits sum_hits_weighted)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (killTest killData subst_killData killedCount count_killed)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p f H M m l W U Y : PTm k}

def incidenceSum (p f H m l Y U i M D a V : PTm k) :=
  let B := companionMatrix p f H
  sumHits killTest M D (FrameImages.count p l f i U B)
    (killData p m l f i Y U B) (scalarVector M D a V)

ipra_subst incidenceSum [subst_sumHits,FrameImages.subst_count,subst_companionMatrix,
  subst_killData,subst_scalarVector]

theorem incidence_sum_killed (p f H m l Y U i D a V : PTm k) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] incidenceSum p f H m l Y U i M D a V ≐
      scalarVector M D (a * killedCount p m l f i Y U (companionMatrix p f H)) V :=
  sum_hits_weighted killTest _ _ _ _ _ hM

theorem incidence_sum (i D a V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hM : Γ ⊢[PRAAx] le one M)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U) :
    Γ ⊢[PRAAx] incidenceSum p f H m l Y U i M D a V ≐
      scalarVector M D (a * kernelImages p f H m l Y U i) V := by
  have h := count_killed f i (companionMatrix p f H) (prime_of_test hf.andE₁) e
  unfold kernelImages
  ipra_rw [incidence_sum_killed _ _ _ _ _ _ _ _ _ _ _ hM,h] using [subst_scalarVector]

theorem fieldRectangle_dual_intertwines (r s A : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    let Y := transpose p (f*r) (f*s) (fieldRectangle p f H r s A)
    Γ ⊢[PRAAx] mul p (f*s) (f*s) (f*r) (companionBlocks p f H s) Y ≐
      mul p (f*s) (f*r) (f*r) Y (companionBlocks p f H r) := by
  have e := fieldRectangle_intertwines r s A hf
  have t := (transpose_mul (f*r) (f*s) (f*s) (fieldRectangle p f H r s A)
    (dualBlocks p f H s) (pos hf)).eqSymm.eqTrans
      ((transpose_eq _ _ _ e.eqSymm).eqTrans (transpose_mul _ _ _ _ _ (pos hf)))
  exact (mul_eq _ _ _ _ (transpose_dualBlocks s hf).eqSymm (.eqRefl _)).eqTrans
    (t.eqTrans (mul_eq _ _ _ _ (.eqRefl _) (transpose_dualBlocks r hf)))

def sourceIncidence (p f H z n h A i M D V : PTm k) :=
  incidenceSum p f H (f*(n+h)) (f*n) (fieldRectangle p f H (n+h) n A) (dualBlocks p f H n)
    i M D (pw z ((n+h)*i)) V

def targetIncidence (p f H z n h A j M D V : PTm k) :=
  incidenceSum p f H (f*n) (f*(n+h))
    (fieldRectangle p f H n (n+h) (transpose (pw p f) (n+h) n A)) (dualBlocks p f H (n+h))
    j M D (pw z (n*j)) V

ipra_subst sourceIncidence [subst_incidenceSum,subst_fieldRectangle,subst_dualBlocks]
ipra_subst targetIncidence [subst_incidenceSum,subst_fieldRectangle,subst_dualBlocks,subst_transpose]

theorem source_incidence (z n h A i D V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sourceIncidence p f H z n h A i M D V ≐
      scalarVector M D (sourceImages p f H z n h A i) V :=
  incidence_sum _ _ _ _ hf hM (fieldRectangle_intertwines (n+h) n A hf)

theorem target_incidence (z n h A j D V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] targetIncidence p f H z n h A j M D V ≐
      scalarVector M D (targetImages p f H z n h A j) V := by
  have count := count_killed f j (companionMatrix p f H) (prime_of_test hf.andE₁)
    (fieldRectangle_dual_intertwines (n+h) n A hf)
  unfold targetIncidence targetImages kernelImages
  ipra_rw [incidence_sum_killed _ _ _ _ _ _ _ _ _ _ _ hM,fieldRectangle_transpose_count (n+h) n A j hf,
    count] using [subst_scalarVector]

#print axioms incidence_sum_killed
#print axioms incidence_sum
#print axioms fieldRectangle_dual_intertwines
#print axioms source_incidence
#print axioms target_incidence

end LeanProofs.IPRA.Algebra.FiniteFields
