import IPRADerivations.Core.QuaternaryTerms
import IPRADerivations.Foundations.GeneratedModels.RectangleCounting

/-! # Counting a box by a map of three indices

Pack the first two indices into one row of a rectangle. A point in
the box supplies positivity of the divisor whenever division is used. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {A B C N r : PTm 1}

private def boxRows (f : PTm 4) (B : PTm 1) : PTm 3 :=
  let b := inst1 B (var 2)
  inst4 f (quo (var 0) b) (rem (var 0) b) (var 1) (var 2)

private theorem boxRows_at (f : PTm 4) (B r k : PTm 1) :
    inst3 (boxRows f B) r k (var 0) = inst4 f (quo r B) (rem r B) k (var 0) := by
  change Syn.subst ![r,k,var 0] (boxRows f B) = _
  simp only [boxRows,subst_inst4,quo,rem,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,inst1_var]

private theorem row_bounds (h : lt r (A * B) ∈ theory D x) :
    lt (quo r B) A ∈ theory D x ∧ lt (rem r B) B ∈ theory D x :=
  mem_and_iff.mp (ipra_fact [h] => QuotientCoordinates.bounds A B r h)

theorem box_injection (f : PTm 4)
    (into : ∀ i j k, lt i A ∈ theory D x → lt j B ∈ theory D x → lt k C ∈ theory D x →
      lt (inst4 f i j k (var 0)) N ∈ theory D x)
    (inj : ∀ i j k u v w, lt i A ∈ theory D x → lt j B ∈ theory D x → lt k C ∈ theory D x →
      lt u A ∈ theory D x → lt v B ∈ theory D x → lt w C ∈ theory D x →
      (inst4 f i j k (var 0) ≐ inst4 f u v w (var 0)) ∈ theory D x →
      (i ≐ u) ∈ theory D x ∧ (j ≐ v) ∈ theory D x ∧ (k ≐ w) ∈ theory D x) :
    le ((A * B) * C) N ∈ theory D x := by
  refine rectangle_injection (boxRows f B) ?_ ?_
  · intro r k hr hk
    rw [boxRows_at]
    exact into _ _ _ (row_bounds hr).1 (row_bounds hr).2 hk
  intro r k s w hr hk hs hw eq
  rw [boxRows_at,boxRows_at] at eq
  obtain ⟨hi,hj⟩ := row_bounds hr
  obtain ⟨hu,hv⟩ := row_bounds hs
  obtain ⟨a,b,c⟩ := inj _ _ _ _ _ _ hi hj hk hu hv hw eq
  refine ⟨?_,c⟩
  ipra_derive [a,b,hj]
  exact QuotientCoordinates.eq_of_quo_rem_eq r s B (le_trans (Common.one_le_succ _) hj) a b

theorem box_surjection (f : PTm 4)
    (onto : ∀ v, lt v N ∈ theory D x → ∃ i j k, lt i A ∈ theory D x ∧ lt j B ∈ theory D x ∧
      lt k C ∈ theory D x ∧ (inst4 f i j k (var 0) ≐ v) ∈ theory D x) :
    le N ((A * B) * C) ∈ theory D x := by
  refine rectangle_surjection (boxRows f B) ?_
  intro v hv
  obtain ⟨i,j,k,hi,hj,hk,eq⟩ := onto v hv
  refine ⟨i * B + j,k,ipra_fact [hi,hj] => Order.mul_add_lt_mul hi hj,hk,?_⟩
  rw [boxRows_at]
  ipra_derive [hj,eq]
  have hd := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have s := div_mod_unique_at hd (congrAdd (mul_comm i B) (.eqRefl j)) hj
  exact (congrInst4 f s.andE₁ s.andE₂ (.eqRefl k) (.eqRefl _)).eqTrans eq

#print axioms box_injection
#print axioms box_surjection

end LeanProofs.IPRA.Foundations.GeneratedModels
