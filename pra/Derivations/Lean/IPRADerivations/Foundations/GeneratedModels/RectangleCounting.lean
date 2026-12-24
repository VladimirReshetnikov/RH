import IPRADerivations.Foundations.GeneratedModels.BoundedSurjections
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Counting a rectangular table by a map of two indices -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {M N R i j : PTm 1}

private def flat (f : PTm 3) (R : PTm 1) : PTm 2 :=
  let r := inst1 R (var 1)
  inst3 f (quo (var 0) r) (rem (var 0) r) (var 1)

private theorem flat_at (f : PTm 3) (R i : PTm 1) :
    inst2 (flat f R) i (var 0) = inst3 f (quo i R) (rem i R) (var 0) := by
  change Syn.subst ![i,var 0] (flat f R) = _
  simp only [flat,subst_inst3,quo,rem,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

private theorem coord (h : lt i (M * R) ∈ theory D x) :
    lt (quo i R) M ∈ theory D x ∧ lt (rem i R) R ∈ theory D x :=
  mem_and_iff.mp (ipra_fact [h] => QuotientCoordinates.bounds M R i h)

theorem rectangle_injection (f : PTm 3)
    (into : ∀ i j, lt i M ∈ theory D x → lt j R ∈ theory D x → lt (inst3 f i j (var 0)) N ∈ theory D x)
    (inj : ∀ i j u v, lt i M ∈ theory D x → lt j R ∈ theory D x →
      lt u M ∈ theory D x → lt v R ∈ theory D x →
      (inst3 f i j (var 0) ≐ inst3 f u v (var 0)) ∈ theory D x →
      (i ≐ u) ∈ theory D x ∧ (j ≐ v) ∈ theory D x) :
    le (M * R) N ∈ theory D x := by
  refine injection_le (flat f R) (var 0) ?_ ?_
  · intro i hi
    rw [flat_at]
    exact into _ _ (coord hi).1 (coord hi).2
  intro i j hi hj eq
  rw [flat_at,flat_at] at eq
  obtain ⟨a,b⟩ := inj _ _ _ _ (coord hi).1 (coord hi).2 (coord hj).1 (coord hj).2 eq
  ipra_derive [a,b,pos := (coord hi).2]
  exact QuotientCoordinates.eq_of_quo_rem_eq i j R (le_trans (Common.one_le_succ _) pos) a b

theorem rectangle_surjection (f : PTm 3)
    (onto : ∀ v, lt v N ∈ theory D x → ∃ i j, lt i M ∈ theory D x ∧ lt j R ∈ theory D x ∧
      (inst3 f i j (var 0) ≐ v) ∈ theory D x) :
    le N (M * R) ∈ theory D x := by
  refine surjection_le (flat f R) ?_
  intro v hv
  obtain ⟨i,j,hi,hj,eq⟩ := onto v hv
  refine ⟨i * R + j,ipra_fact [hi,hj] => Order.mul_add_lt_mul hi hj,?_⟩
  rw [flat_at]
  ipra_derive [hj,eq]
  have hd := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have s := div_mod_unique_at hd (congrAdd (mul_comm i R) (.eqRefl j)) hj
  exact (congrInst3 f s.andE₁ s.andE₂ (.eqRefl _)).eqTrans eq

#print axioms rectangle_injection
#print axioms rectangle_surjection

end LeanProofs.IPRA.Foundations.GeneratedModels
