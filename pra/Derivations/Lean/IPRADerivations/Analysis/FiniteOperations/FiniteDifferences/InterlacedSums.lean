import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ControlledVariation
import IPRADerivations.Core.OffsetOrder

/-! # Comparing two sums sampled inside successive intervals

Each interval contains one point from each sample. Their order may
vary. Sum the decreases from one left endpoint to the next, so the
spacing and number of sample points do not multiply the error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation mem_or_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open NaturalDistance

variable {M : PRAModel} {x : M.V} {f g : PTm 2} {N y i j u v : PTm 1}

theorem controls.anti (h : controls M x f g N y) (ij : le i j ∈ theory M x)
    (hj : le j N ∈ theory M x) : le (inst2 g j y) (inst2 g i y) ∈ theory M x :=
  ipra_fact [gap := h.gap ij hj] => le_trans (le_add_left _ _) gap

theorem controls.interval (h : controls M x f g N y)
    (iu : le i u ∈ theory M x) (uj : le u j ∈ theory M x)
    (iv : le i v ∈ theory M x) (vj : le v j ∈ theory M x) (hj : le j N ∈ theory M x) :
    le (absd (inst2 f u y) (inst2 f v y) + inst2 g j y) (inst2 g i y) ∈ theory M x := by
  have hu := ipra_fact [uj,hj] => le_trans uj hj
  have hv := ipra_fact [vj,hj] => le_trans vj hj
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (le_total u v)) with uv | vu
  · ipra_derive [left := h.anti iu hu,mid := h.gap uv hv,right := h.anti vj hj]
    exact le_trans (add_le_add_left _ right) (le_trans mid left)
  · ipra_derive [left := h.anti iv hv,mid := h.gap vu hu,right := h.anti uj hj]
    exact le_trans (add_le_add₂ (Order.le_of_eq (absd_symm _ _)) right) (le_trans mid left)

def sample (f a : PTm 2) := inst2 f a (var 1)

theorem inst2_sample {n : ℕ} (f a : PTm 2) (i y : PTm n) :
    inst2 (sample f a) i y = inst2 f (inst2 a i y) y := by
  unfold sample
  rw [inst2, subst_inst2]
  rfl

def intervals (M : PRAModel) (x : M.V) (a b w : PTm 2) (L N y : PTm 1) : Prop :=
  ∀ i, lt i L ∈ theory M x →
    let lo := inst2 w i y
    let hi := inst2 w (succ i) y
    le lo (inst2 a i y) ∈ theory M x ∧ le (inst2 a i y) hi ∈ theory M x ∧
    le lo (inst2 b i y) ∈ theory M x ∧ le (inst2 b i y) hi ∈ theory M x ∧ le hi N ∈ theory M x

theorem controls.interlaced (h : controls M x f g N y) (a b w : PTm 2) (L : PTm 1)
    (inside : intervals M x a b w L N y) :
    le (absd (ap2 (sumF (sample f a)) L y) (ap2 (sumF (sample f b)) L y) +
      inst2 g (inst2 w L y) y) (inst2 g (inst2 w zero y) y) ∈ theory M x := by
  let e := adB (sample f a) (sample f b)
  let p := sample g w
  have all := (bounded_iff M x (le (inst2 e (var 0) (Syn.shift y) +
    inst2 p (succ (var 0)) (Syn.shift y)) (inst2 p (var 0) (Syn.shift y))) trivial L).mpr (by
      intro i hi
      simp only [subst_le,PTm.subst_add,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
        ConciseIPRA.PTm.subst_succ]
      simp only [e,p,inst2_adB,inst2_sample]
      obtain ⟨iu,uj,iv,vj,hj⟩ := inside i hi
      exact h.interval iu uj iv vj hj)
  have telescoped := ipra_fact [all] => sum_le_of_decrease e p L y all
  simp only [p,inst2_sample] at telescoped
  ipra_derive [telescoped]
  exact le_trans (add_le_add_right _ (absd_sum _ _ _ _)) telescoped

#print axioms controls.anti
#print axioms controls.interval
#print axioms controls.interlaced

end LeanProofs.IPRA.Analysis.RowVariation
