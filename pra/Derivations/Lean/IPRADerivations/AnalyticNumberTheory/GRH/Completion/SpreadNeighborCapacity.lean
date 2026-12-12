import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborWidth

/-! A descending list need not know the number of distinct classes
or shell marks before choosing its lengths. Multiply the previous
raw length by the bound on all vector codes at that rank. This gives
a slot for every pair (compact class, enumerated mark) at the next
lower rank. Unused slots can repeat admissible candidates. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open SpreadNeighborColumn (bound subst_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def capacity (A : Program) (y : PTm n) :=
  succ (bound (inst1 A.base.size y) (inst1 A.params.limit y))

def stride (A : Program) : PTm 2 :=
  let h := inst1 A.height (var 1)
  A.capacity (pairT (monus h (succ (var 0))) (var 1))

def length (A : Program) (seed : PTm 1) (i x : PTm n) :=
  inst1 seed x * ap2 (prodF A.stride) (monus (inst1 A.height x) (succ i)) x

def lengths (A : Program) (seed : PTm 1) : PTm 1 :=
  A.length seed (fstT (var 0)) (sndT (var 0))

def sized (A : Program) (seed : PTm 1) : Program :=
  {A with base := {A.base with atlas := {A.base.atlas with rows := A.lengths seed}}}

ipra_subst capacity [subst_bound,subst_inst1]
ipra_subst length [subst_inst1]

variable {A : Program} {seed : PTm 1} {x y i t j : PTm n}

theorem filter_bound (F : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] le (rank F N y) N := by
  refine le_congr (.eqRefl _) (Common.mul_one_right _) (sum_le_uniform_bound (sgB F) ?_)
  ipra_enter [hi]
  rw [inst2_sgB]
  exact Common.sg_le_one _

theorem classes_bound (A : Program) (x : PTm n) :
    Γ ⊢[PRAAx] le (A.classesAt x) (inst1 A.counts x) := filter_bound _ _ _

theorem marks_bound (A : Program) (t y : PTm n) :
    Γ ⊢[PRAAx] le (inst2 A.install.atlas.atlas.marks t y) (A.capacity y) := by
  have a : Γ ⊢[PRAAx] SpreadNeighborShellProgram.parameters A.install.params A.base.size
      (inst1 A.params.forms y) (inst1 A.base.size y) (inst1 A.params.limit y) y :=
    .andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))
  refine le_congr (SpreadNeighborShellProgram.marks_at A.install.base.forms t a).eqSymm (.eqRefl _) ?_
  exact filter_bound _ _ _

theorem stride_at (A : Program) (j x : PTm n) :
    inst2 A.stride j x = A.capacity (pairT (monus (inst1 A.height x) (succ j)) x) := by
  ipra_eval [stride,subst_capacity,subst_inst1]

theorem count_sized (A : Program) (seed : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (A.sized seed).counts (pairT i x) ≐ A.length seed i x := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] (A.lengths seed) ≐ _
  simp only [lengths,subst_length,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [fst_pair,snd_pair] using [subst_length]

theorem top_count (A : Program) (seed : PTm 1) (i x : PTm n)
    (ht : Γ ⊢[PRAAx] inst1 A.height x ≐ succ i) :
    Γ ⊢[PRAAx] inst1 (A.sized seed).counts (pairT i x) ≐ inst1 seed x := by
  refine (count_sized A seed i x).eqTrans ?_
  unfold length
  ipra_rw [ht,monus_self,prod_zero,Common.mul_one_right]

theorem length_step (A : Program) (seed : PTm 1)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    Γ ⊢[PRAAx] A.length seed i x ≐ A.length seed (succ i) x * A.capacity (pairT (succ i) x) := by
  let h := inst1 A.height x
  let m := monus (inst1 A.height x) (succ (succ i))
  have e := Common.monus_succ_of_lt hi
  have f : Γ ⊢[PRAAx] monus (inst1 A.height x) (succ m) ≐ succ i :=
    (congrMonus (.eqRefl h) e.eqSymm).eqTrans (Common.monus_monus_of_le (le_of_lt hi))
  have z : Γ ⊢[PRAAx] inst2 A.stride m x ≐ A.capacity (pairT (succ i) x) := by
    rw [stride_at]
    ipra_rw [f] using [subst_capacity]
  unfold length
  refine (congrMul (.eqRefl _) (congrAp2 (prodF A.stride) e (.eqRefl _))).eqTrans ?_
  refine (congrMul (.eqRefl _) ((prod_succ A.stride m x).eqTrans (congrMul (.eqRefl _) z))).eqTrans ?_
  dsimp only [m]
  ipra_ring

theorem available (A : Program) (seed : PTm 1)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    Γ ⊢[PRAAx] inst1 (A.sized seed).counts (pairT i x) ≐
      inst1 (A.sized seed).counts (pairT (succ i) x)*A.capacity (pairT (succ i) x) :=
  (count_sized _ _ _ _).eqTrans ((length_step A seed hi).eqTrans
    (congrMul (count_sized _ _ _ _).eqSymm (.eqRefl _)))

#print axioms classes_bound
#print axioms marks_bound
#print axioms available

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
