import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedRowVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ControlledVariation
import IPRADerivations.Core.Descent

/-! # Comparing two rows in a signed difference table

The row number is part of the parameter. Specialize the same program
at two parameters to compare consecutive rows at a model point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector subst_selector)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pull (f : PTm 2) (z : PTm 1) : PTm 2 := inst2 f (var 0) (inst1 z (var 1))

theorem inst2_pull (f : PTm 2) (z : PTm 1) (k y : PTm n) :
    inst2 (pull f z) k y = inst2 f k (inst1 z y) := by
  unfold pull
  rw [inst2,subst_inst2,subst_inst1]
  rfl

theorem pull_variation (f : PTm 2) (z : PTm 1) (d y : PTm n) :
    Γ ⊢[PRAAx] V (pull f z) d y ≐ V f d (inst1 z y) := by
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [inst2_adB,inst2_shiftBody,inst2_pull]
  unfold Syn.shift
  rw [subst_inst1]
  exact .eqRefl _

def row (f : ZT 2) (z : PTm 1) : ZT 2 := ⟨pull f.pos z,pull f.neg z⟩

theorem entry_row (f : ZT 2) (z k : PTm 1) :
    entry (row f z) k (var 0) = entry f k z := by
  simp only [row,entry,inst2_pull,inst1_var]

theorem selector_row (f : ZT 2) (z : PTm 1) : selector (row f z) = pull (selector f) z :=
  (subst_selector ![var 0,inst1 z (var 1)] f).symm

variable {M : PRAModel} {x : M.V}

theorem change (f : ZT 2) (d a b : PTm 1)
    (last : ZT.eq (entry f d a) (entry f d b) ∈ theory M x)
    (rows : ∀ j, lt j d ∈ theory M x →
      ZT.eq (entry f j b) (entry f j a + entry f (succ j) a) ∈ theory M x) :
    le (absd (inst2 (selector f) zero a) (inst2 (selector f) zero b) +
      V (selector f) d b) (V (selector f) d a) ∈ theory M x := by
  let y := (var 0 : PTm 1)
  have all := (bounded_iff M x (ZT.eq (entry (row f b) (var 0) (Syn.shift y))
    (entry (row f a) (var 0) (Syn.shift y) + entry (row f a) (succ (var 0)) (Syn.shift y)))
    trivial d).mpr (by
      intro j hj
      simp only [ZT.subst_eq,ZT.subst_add,subst_entry,Syn.subst_var,Syn.inst_zero,
        Syn.subst_inst_shift,ConciseIPRA.PTm.subst_succ,y,entry_row]
      exact rows j hj)
  have endpt : ZT.eq (entry (row f a) d y) (entry (row f b) d y) ∈ theory M x := by
    simpa only [y,entry_row] using last
  have result := ipra_fact [endpt,all] => sign_decrease _ _ _ _ endpt all
  simp only [selector_row,inst2_pull,y,inst1_var] at result
  ipra_derive [result]
  refine le_congr (congrAdd (.eqRefl _) ?_) ?_ result
  · simpa only [y,inst1_var] using pull_variation (selector f) b d y
  · simpa only [y,inst1_var] using pull_variation (selector f) a d y

#print axioms pull_variation
#print axioms change

end LeanProofs.IPRA.Analysis.RowVariation
