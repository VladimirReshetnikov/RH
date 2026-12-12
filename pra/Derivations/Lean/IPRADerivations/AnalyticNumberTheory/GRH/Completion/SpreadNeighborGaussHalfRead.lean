import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussHalfCode

/-! Equal codes give the same terminal digits and the same
Euclidean quotient when each initial digit is doubled. These
two facts are independent of the polar probes. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

theorem same_slot (A : System) (h k j x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x)
    (hj : Γ ⊢[PRAAx] lt j (inst1 (tail A) x)) :
    let q := inst1 A.q x
    let w := width (inst1 A.f x)
    Γ ⊢[PRAAx] slot q w h j ≐ slot q w k j :=
  (read _ _ _ _ hq hj).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans (read _ _ _ _ hq hj))

theorem unchanged (A : System) (h k i x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x))
    (ge : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) i) :
    Γ ⊢[PRAAx] digit (inst1 A.q x) h i ≐ digit (inst1 A.q x) k i := by
  let w := width (inst1 A.f x)
  let j := monus i w
  have a : Γ ⊢[PRAAx] le w i := le_trans (by ipra_le!) ge
  have b := eq_add_of_le a
  have c := Common.le_add_monus (Γ := Γ) (inst1 A.d x) w
  have l : Γ ⊢[PRAAx] le w j := by ipra_le! with [b,ge]
  have t := same_slot A _ _ j _ hq e (by rw [tail_at]; ipra_le! with [hi,b,c])
  have u := (late _ _ _ _ l).eqSymm.eqTrans (t.eqTrans (late _ _ _ _ l))
  ipra_rw [b] using [subst_digit]
  exact u

theorem terminal (A : System) (h k x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x) :
    Γ ⊢[PRAAx] agree (inst1 A.q x) (inst1 A.d x) (two*width (inst1 A.f x)) h k := by
  unfold agree
  ipra_enter [hi,ge] with [hq,e] using [subst_digit,subst_width,subst_inst1]
  exact unchanged A _ _ _ _ hq e hi ge

theorem pair (A : System) (h k j x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x)
    (hj : Γ ⊢[PRAAx] lt j (width (inst1 A.f x))) :
    let q := inst1 A.q x
    let w := width (inst1 A.f x)
    Γ ⊢[PRAAx] (top q h j ≐ top q k j) ⋏ (top q h (w+j) ≐ top q k (w+j)) := by
  intro q w
  have p : Γ ⊢[PRAAx] le two q := by ipra_le! with [hq]
  have c := Common.le_add_monus (Γ := Γ) (inst1 A.d x) w
  have t := same_slot A _ _ j _ hq e (by rw [tail_at]; ipra_le! with [dim,hj,c])
  exact euclid_unique ((early _ _ _ _ hj).eqSymm.eqTrans (t.eqTrans (early _ _ _ _ hj)))
    (top_lt _ _ _ p) (top_lt _ _ _ p)

theorem initial (A : System) (h k i x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (two*width (inst1 A.f x)) (inst1 A.d x))
    (e : Γ ⊢[PRAAx] inst2 (code A) h x ≐ inst2 (code A) k x)
    (hi : Γ ⊢[PRAAx] lt i (two*width (inst1 A.f x))) :
    Γ ⊢[PRAAx] top (inst1 A.q x) h i ≐ top (inst1 A.q x) k i := by
  ipra_rcases lt_or_le i (width (inst1 A.f x)) as u | v with [hq,dim,e,hi]
  · exact (pair A _ _ _ _ hq dim e u).andE₁
  have t := eq_add_of_le v
  ipra_rw [t] using [subst_top]
  exact (pair A _ _ _ _ hq dim e (by ipra_le! with [t,hi])).andE₂

end Doubled

#print axioms Doubled.initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
