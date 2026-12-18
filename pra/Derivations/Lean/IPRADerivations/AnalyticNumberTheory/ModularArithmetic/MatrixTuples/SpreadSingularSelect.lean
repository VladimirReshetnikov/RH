import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPartition

/-! Enumerate retained words in increasing order. Their
matrices determine their indices in the retained list by
radix uniqueness and the rank of the selected word. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_zero rank_succ)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (K : PTm 2) (p N s t : PTm n) := size K (volume p N s) (args p N s t)

def pick (K : PTm 2) (p N s i z : PTm n) := sel K i (volume p N s) z

def selected (K : PTm 2) : PTm 2 :=
  let z := var 1
  pick K (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (var 0) z

ipra_subst amount
ipra_subst pick [sel,Foundations.BoundedReflection.wit]

theorem selected_at (K : PTm 2) (p N s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (selected K) i (args p N s t) ≐ pick K p N s i (args p N s t) := by
  unfold args
  ipra_eval [selected,subst_pick]

theorem selection (K : PTm 2) (p N s t i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (amount K p N s t)) :
    let z := args p N s t
    let w := inst2 (selected K) i z
    Γ ⊢[PRAAx] lt w (volume p N s) ⋏ neg (inst2 K w z ≐ zero) ⋏ size K w z ≐ i := by
  intro z w
  unfold w z
  ipra_rw [selected_at] using [subst_inst2,subst_size,neg]
  exact sel_spec K hi

theorem distinct (K : PTm 2) (p N s t i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (amount K p N s t)) :
    Γ ⊢[PRAAx] uniqueAt (table (selected K)) p N s (args p N s t) (amount K p N s t) i := by
  unfold uniqueAt
  ipra_enter [hj,eq] with [hp,hn,hi] using [subst_args,subst_amount,subst_sameTuple]
  have a := selection K _ _ _ _ _ hi
  have b := selection K _ _ _ _ _ hj
  have e := tuple_eq (selected K) _ _ _ _ _ _ hp hn a.andE₁ b.andE₁ eq
  exact a.andE₂.andE₂.eqSymm.eqTrans ((congrAp2 (sumF (sgB K)) e (.eqRefl _)).eqTrans b.andE₂.andE₂)

#print axioms selection
#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
