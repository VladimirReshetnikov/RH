import IPRADerivations.Core.Descent
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Assigning the active rows of a list to numbered blocks

The block number is the quotient by the original length. The
remainder reads the original row. Require its flag to be one and
its assigned block to equal the quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks

open_ipra
open ModelCompleteness (PRAModel)

def assigned (f g : PTm 2) (N : PTm 1) : PTm 2 :=
  let width := inst1 N (var 1)
  let read (r : PTm 2) := inst2 r (rem (var 0) width) (var 1)
  eqb (pairT (read f) (read g)) (pairT one (quo (var 0) width))

variable {M : PRAModel} {x : M.V} {f g : PTm 2} {N J i j : PTm 1}

theorem assigned_iff :
    (inst2 (assigned f g N) j (var 0) ≐ one) ∈ theory M x ↔
      (inst2 f (rem j N) (var 0) ≐ one) ∈ theory M x ∧
      (inst2 g (rem j N) (var 0) ≐ quo j N) ∈ theory M x := by
  have read : inst2 (assigned f g N) j (var 0) =
      eqb (pairT (inst2 f (rem j N) (var 0)) (inst2 g (rem j N) (var 0))) (pairT one (quo j N)) := by
    change Syn.subst ![j,var 0] (assigned f g N) = _
    simp only [assigned,subst_eqb,subst_pairT,subst_inst2,rem,quo,subst_ap2,subst_inst1,
      Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var,one,PTm.subst_succ,PTm.subst_zero]
  rw [read]
  constructor
  · intro h
    exact mem_and_iff.mp (ipra_fact [h] => pair_components (Common.eq_of_eqb h))
  · rintro ⟨hit,block⟩
    exact ipra_fact [hit,block] => eqb_of_eq (congrPairT hit block)

theorem place (hn : le one N ∈ theory M x) (hi : lt i N ∈ theory M x)
    (hit : (inst2 f i (var 0) ≐ one) ∈ theory M x)
    (fit : lt (inst2 g i (var 0)) J ∈ theory M x) :
    ∃ j, lt j (N * J) ∈ theory M x ∧ (inst2 (assigned f g N) j (var 0) ≐ one) ∈ theory M x ∧
      (rem j N ≐ i) ∈ theory M x := by
  let t := inst2 g i (var 0)
  have qr := ipra_fact [hn,hi] => BlockSum.qr_block (i := t) (Common.pos_of_one_le hn) hi
  obtain ⟨q,r⟩ := mem_and_iff.mp qr
  refine ⟨t * N + i,?_,assigned_iff.mpr ⟨?_,?_⟩,r⟩
  · ipra_derive [hn,q,fit]
    exact Division.lt_mul_of_quo_lt (Common.pos_of_one_le hn) (lt_congr q.eqSymm (.eqRefl _) fit)
  · exact ipra_fact [r,hit] => (congrInst2 f r (.eqRefl _)).eqTrans hit
  · exact ipra_fact [r,q] => (congrInst2 g r (.eqRefl _)).eqTrans q.eqSymm

#print axioms assigned_iff
#print axioms place

end LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks
