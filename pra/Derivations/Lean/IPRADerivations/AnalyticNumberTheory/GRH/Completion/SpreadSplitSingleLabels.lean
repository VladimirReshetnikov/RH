import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAggregate
import IPRADerivations.Foundations.FilteredAll

/-! # The always-true selector for allowed labels

On a positive number of places, every tuple from the allowed list
has a marked member if the marking test is constantly one. Hence
the rank and the indexed tuple agree with the unfiltered enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (keepsAll rank_of_all sel_of_all)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_intro one_ne_zero)
open Labels (accept goodCount amount data)
open Labels.Tuples (occurs base mark occurs_at mark_at subst_base)
open SpreadSingular (subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s i : PTm n}

theorem Green.marks_all (z : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] keepsAll (occurs accept one) (pw (base accept z) s) (pairT s z) := by
  unfold keepsAll
  ipra_enter [_hi] with [hs] using [subst_base]
  ipra_scope u sh Δ shifting [s,z]
  have a : Δ ⊢[PRAAx] inst2 (mark accept one) zero (pairT z' u) ≐ one := by
    simpa only [SumTactics.inst2_one] using mark_at (Γ := Δ) accept one z' u zero
  have e := (occurs_at (Γ := Δ) accept one s' z' u).eqTrans
    (ex_intro _ (.impI (one_ne_zero _ (a.wk.eqSymm.eqTrans .hyp0))) hs)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem Green.tuple_all (z : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hi : Γ ⊢[PRAAx] lt i (pw (base accept z) s)) :
    Γ ⊢[PRAAx] tuple one s z i ≐ i :=
  sel_of_all (marks_all z hs) hi

theorem Labels.good_all (p r M y : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] goodCount one p r M s y ≐ pw (amount p r M) s := by
  let z := Tuples.params (pw p (succ r)) (data p r M) y
  have a : Γ ⊢[PRAAx] base accept z ≐ amount p r M := by
    unfold base z Tuples.params amount accept
    ipra_pair_simp using [subst_size]
  exact (rank_of_all (Green.marks_all z hs) (le_refl _)).eqTrans (congrAp2 powF (.eqRefl _) a)

theorem Labels.good_single (p r M y : PTm n) :
    Γ ⊢[PRAAx] goodCount one p r M one y ≐ amount p r M :=
  (good_all p r M y (le_refl _)).eqTrans (pw_one _)

theorem Bessel.allowedMass_count (p r k M : PTm n) :
    let z := rootData p (SpreadDualVolume.dimension r k)
    Γ ⊢[PRAAx] allowedMass p r k M ≐
      singleMass one p r k M (goodCount one p (two*r+k) M one z) :=
  congrAp2 _ (Labels.good_single _ _ _ _).eqSymm (.eqRefl _)

#print axioms Green.tuple_all
#print axioms Labels.good_single
#print axioms Bessel.allowedMass_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
