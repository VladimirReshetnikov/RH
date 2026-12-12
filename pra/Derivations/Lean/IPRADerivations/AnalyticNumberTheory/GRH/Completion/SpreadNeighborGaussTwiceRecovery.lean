import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTwice

/-! Recover twice each initial digit modulo q from a doubled
probe and the unchanged terminal digits. No division by two
modulo q is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

theorem cross (q a e h k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (v : Γ ⊢[PRAAx] rem a q ≐ rem (two*e) q) :
    Γ ⊢[PRAAx] rem (h*a+e*(two*k)) q ≐ rem (k*a+e*(two*h)) q := by
  have p := Common.pos_of_two_le hq
  refine (rem_add_congr p (rem_mul_congr p (.eqRefl _) v) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (rem_add_congr p (rem_mul_congr p (.eqRefl _) v) (.eqRefl _)).eqSymm)
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

theorem equal_at {q d m h k j : PTm n} (a : Γ ⊢[PRAAx] agree q d m h k)
    (hj : Γ ⊢[PRAAx] lt j d) (u : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] digit q h j ≐ digit q k j := by
  ipra_elim a at j with [hj,u] using [agree,subst_digit]

theorem row_at {A : System} {V : PTm 2} {m i j x : PTm n}
    (e : Γ ⊢[PRAAx] row A V m i x) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rem (entry A V i j x) (inst1 A.q x) ≐ rem (two*eqb i j) (inst1 A.q x) := by
  ipra_elim e at j with [hj] using [row,subst_entry,subst_inst1]

theorem compare (A : System) (V : PTm 2) (m i h k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x))
    (e : Γ ⊢[PRAAx] row A V m i x)
    (a : Γ ⊢[PRAAx] agree (inst1 A.q x) (inst1 A.d x) m h k) :
    let q := inst1 A.q x
    let d := inst1 A.d x
    let f := inst1 A.f x
    let b := inst1 A.r x
    let z := inst1 A.z x
    let v := inst2 V i x
    Γ ⊢[PRAAx] rem (polar A.T q d f b h v z + two*digit q k i) q ≐
      rem (polar A.T q d f b k v z + two*digit q h i) q := by
  dsimp only
  refine (congrAp2 remF (mixed A i _ h k x hi).eqSymm (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (mixed A i _ k h x hi) (.eqRefl _)))
  apply rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hq)
  ipra_enter [hj] with [hq,e,a] using [subst_inst1,subst_data,subst_row,subst_agree]
  ipra_rw [term,term]
  ipra_rcases lt_or_le (var 0) (Syn.shift m) as early | late with [a,e,hq,hj]
  · exact cross _ _ _ _ _ hq (row_at e early)
  · have t := equal_at a hj late
    ipra_rw [t]

theorem times_two (A : System) (V : PTm 2) (m i h k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hd : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (hi : Γ ⊢[PRAAx] lt i m) (e : Γ ⊢[PRAAx] block A V m x)
    (rh : Γ ⊢[PRAAx] A.radical h x) (rk : Γ ⊢[PRAAx] A.radical k x)
    (a : Γ ⊢[PRAAx] agree (inst1 A.q x) (inst1 A.d x) m h k) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (two*digit q h i) q ≐ rem (two*digit q k i) q := by
  intro q
  have t : Γ ⊢[PRAAx] lt (inst2 V i x) (A.size x) ⋏ row A V m i x := by
    ipra_elim e at i with [hi] using [block,subst_row,System.subst_size]
  have u : Γ ⊢[PRAAx] A.rate h (inst2 V i x) x ≐ zero := by
    ipra_elim rh at (inst2 V i x) with [t.andE₁] using [System.radical,System.subst_rate,System.subst_size]
  have v : Γ ⊢[PRAAx] A.rate k (inst2 V i x) x ≐ zero := by
    ipra_elim rk at (inst2 V i x) with [t.andE₁] using [System.radical,System.subst_rate,System.subst_size]
  have p := Common.pos_of_two_le hq
  have c := compare A V _ _ h k x hq (le_trans hi hd) t.andE₂ a
  exact ((rem_add_congr p (v.eqTrans (rem_zero q).eqSymm) (.eqRefl (rem (two*digit q h i) q))).eqTrans
    (congrAp2 remF (zero_add _) (.eqRefl _))).eqSymm.eqTrans (c.eqSymm.eqTrans
      ((rem_add_congr p (u.eqTrans (rem_zero q).eqSymm) (.eqRefl _)).eqTrans
        (congrAp2 remF (zero_add _) (.eqRefl _))))


end Doubled

#print axioms Doubled.times_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
