import IPRADerivations.Foundations.BoundedImageSamples
import IPRADerivations.Foundations.GeneratedModels.BoxCounting

/-! # Comparing boxes with two common image sizes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open BoundedClasses (sample imageSize sample_lt sample_cover sample_injective)

variable {D : PRAModel} {x : D.V} {L A B : PTm 1}

private def grid (f : PTm 4) (F G : PTm 2) (L : PTm 1) : PTm 4 :=
  let z : PTm 4 := var 3
  let l := inst1 L z
  inst4 f (sample F l z (var 0)) (sample G l z (var 1)) (var 2) z

private theorem grid_at (f : PTm 4) (F G : PTm 2) (L i j k : PTm 1) :
    inst4 (grid f F G L) i j k (var 0) =
      inst4 f (sample F L (var 0) i) (sample G L (var 0) j) k (var 0) := by
  change Syn.subst ![i,j,k,var 0] (grid f F G L) = _
  have last : (![i,j,k,var 0] : Fin 4 → PTm 1) 3 = var 0 := rfl
  simp only [last,grid,subst_inst4,BoundedClasses.subst_sample,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,inst1_var]

variable {F G : PTm 2}

/-- The second output label can be read first. Once its representative
is identified, the first output label and the last coordinate follow. -/
theorem image_box_injection (f : PTm 4)
    (into : ∀ i j k, lt i L ∈ theory D x → lt j L ∈ theory D x → lt k A ∈ theory D x →
      lt (inst4 f i j k (var 0)) L ∈ theory D x)
    (inj : ∀ i j k u v w, lt i L ∈ theory D x → lt j L ∈ theory D x → lt k A ∈ theory D x →
      lt u L ∈ theory D x → lt v L ∈ theory D x → lt w A ∈ theory D x →
      (inst4 f i j k (var 0) ≐ inst4 f u v w (var 0)) ∈ theory D x →
      (inst2 G j (var 0) ≐ inst2 G v (var 0)) ∈ theory D x ∧
        ((j ≐ v) ∈ theory D x → (inst2 F i (var 0) ≐ inst2 F u (var 0)) ∈ theory D x ∧
          (k ≐ w) ∈ theory D x)) :
    le ((imageSize F L (var 0) * imageSize G L (var 0)) * A) L ∈ theory D x := by
  refine box_injection (grid f F G L) ?_ ?_
  · intro i j k hi hj hk
    rw [grid_at]
    exact into _ _ _ (ipra_fact [hi] => sample_lt hi) (ipra_fact [hj] => sample_lt hj) hk
  intro i j k u v w hi hj hk hu hv hw eq
  rw [grid_at,grid_at] at eq
  obtain ⟨g,rest⟩ := inj _ _ _ _ _ _ (ipra_fact [hi] => sample_lt hi)
    (ipra_fact [hj] => sample_lt hj) hk (ipra_fact [hu] => sample_lt hu)
    (ipra_fact [hv] => sample_lt hv) hw eq
  have jv := ipra_fact [hj,hv,g] => sample_injective hj hv g
  have se : (sample G L (var 0) j ≐ sample G L (var 0) v) ∈ theory D x := by
    ipra_derive [jv]
    ipra_rw [jv] using [BoundedClasses.subst_sample]
  obtain ⟨a,b⟩ := rest se
  exact ⟨ipra_fact [hi,hu,a] => sample_injective hi hu a,jv,b⟩

/-- For the cover we may choose the second image after reading the
canonical representative of the first one. -/
theorem image_box_surjection (g : PTm 4)
    (onto : ∀ y, lt y L ∈ theory D x → ∀ i, lt i L ∈ theory D x →
      (inst2 F y (var 0) ≐ inst2 F i (var 0)) ∈ theory D x →
      ∃ j k, lt j L ∈ theory D x ∧ lt k B ∈ theory D x ∧ ∀ v, lt v L ∈ theory D x →
        (inst2 G j (var 0) ≐ inst2 G v (var 0)) ∈ theory D x →
        (inst4 g i v k (var 0) ≐ y) ∈ theory D x) :
    le L ((imageSize F L (var 0) * imageSize G L (var 0)) * B) ∈ theory D x := by
  refine box_surjection (grid g F G L) ?_
  intro y hy
  obtain ⟨hi,eq⟩ := mem_and_iff.mp (ipra_fact [hy] => sample_cover F (var 0) hy)
  obtain ⟨j,k,hj,hk,h⟩ := onto y hy _ (ipra_fact [hi] => sample_lt hi) eq
  obtain ⟨hv,ev⟩ := mem_and_iff.mp (ipra_fact [hj] => sample_cover G (var 0) hj)
  refine ⟨_,_,k,hi,hv,hk,?_⟩
  rw [grid_at]
  exact h _ (ipra_fact [hv] => sample_lt hv) ev

theorem image_box_compare (pos : le one L ∈ theory D x)
    (inj : le ((imageSize F L (var 0) * imageSize G L (var 0)) * A) L ∈ theory D x)
    (onto : le L ((imageSize F L (var 0) * imageSize G L (var 0)) * B) ∈ theory D x) :
    le A B ∈ theory D x := by
  ipra_derive [pos,inj,onto]
  exact Common.mul_cancel_le (Common.one_le_mul _ _ (BoundedClasses.imageSize_pos F _ pos)
    (BoundedClasses.imageSize_pos G _ pos)) (le_trans inj onto)

#print axioms image_box_injection
#print axioms image_box_surjection
#print axioms image_box_compare

end LeanProofs.IPRA.Foundations.GeneratedModels
