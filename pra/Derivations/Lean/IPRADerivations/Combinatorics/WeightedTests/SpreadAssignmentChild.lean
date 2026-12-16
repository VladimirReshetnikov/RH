import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentInsert

/-! # Compute both the rank and the refining assignment index

The parent is a partial assignment packed in radix q, with f places.
A vector query supplies a nonzero label for its first vacant place. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RadixInsert (insert_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (child subst_contains)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V X A : PTm 2} {q f x z G t : PTm n}

def rank : PTm 2 := size (fstT (var 1)) (fstT (sndT (var 1))) (var 0)

def refineAt (A : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let p := sndT (var 1)
  extend (fstT p) (fstT (sndT p)) x (inst2 A zero (var 0))

theorem rank_at (q f x z : PTm n) :
    Γ ⊢[PRAAx] inst2 rank x (params q f z) ≐ size q f x := by
  ipra_eval [rank,params,subst_size]

theorem rank_le (q f x z : PTm n) :
    Γ ⊢[PRAAx] le (inst2 rank x (params q f z)) f :=
  le_congr (rank_at _ _ _ _).eqSymm (.eqRefl _) (size_le _ _ _)

theorem refineAt_at (A : PTm 2) (q f x z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (refineAt A) t (pairT x (params q f z)) ≐ extend q f x (inst2 A zero t) := by
  ipra_eval [refineAt,params,subst_extend,subst_inst2]

def records (V A X : PTm 2) (G q j z t : PTm n) :=
  le one (inst2 A zero t) ⋏ lt (inst2 A zero t) q ⋏
    represented X V G j (inst2 A zero t) z t

ipra_subst records

theorem child_of_records (hq : Γ ⊢[PRAAx] le one q)
    (small : Γ ⊢[PRAAx] lt (size q f x) f)
    (h : Γ ⊢[PRAAx] records V A X G q (firstVacant q f x) z t) :
    Γ ⊢[PRAAx] child (fixer V) rank (refineAt A) X (pred (pw q f)) G (params q f z) x t := by
  dsimp only [child]
  ipra_rw [refineAt_at A q f x z t,rank_at q f x z,rank_at q f _ z]
    using [subst_contains,subst_inst2,subst_pairT]
  exact .andI (lt_congr (.eqRefl _) (Common.pos_of_one_le (pw_one_le hq f))
    (insert_lt _ _ _ _ hq)) (.andI (growth hq small h.andE₁ h.andE₂.andE₁)
      (preserved hq small h.andE₂.andE₁ h.andE₂.andE₂))

#print axioms rank_le
#print axioms child_of_records

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
