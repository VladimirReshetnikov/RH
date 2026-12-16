import IPRADerivations.Core.Search
import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePivot

/-! # Bounded search for a normalized kernel vector

Search pairs of a coordinate and a base-q vector. Both bounds
are checked in the test because the pairing interval also contains
codes outside the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Search (mu search_spec search_found)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def penalty (K : PTm 2) (q k s z j v : PTm n) :=
  (monus (succ j) k + monus (succ v) (pw q k)) +
    (monus one (eqb (digit q v j) one) + monus one (inst2 K s (pairT v z)))

ipra_subst penalty

def probe (K : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  penalty K (fstT a) (sndT a) (fstT b) (sndT b) (fstT (var 0)) (sndT (var 0))

def bound (q k : PTm n) := succ (pairT k (pw q k))

def findPivot (K : PTm 2) (q k s z : PTm n) :=
  mu (probe K) (bound q k) (pairT (pairT q k) (pairT s z))

def failed (K : PTm 2) (q k s z : PTm n) :=
  monus one (eqb (findPivot K q k s z) (bound q k))

ipra_subst bound
ipra_subst findPivot [mu]
ipra_subst failed

theorem probe_at (K : PTm 2) (q k s z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (probe K) a (pairT (pairT q k) (pairT s z)) ≐
      penalty K q k s z (fstT a) (sndT a) := by
  ipra_eval [probe,subst_penalty]

theorem found {K : PTm 2} {q k s z j v : PTm n}
    (hj : Γ ⊢[PRAAx] lt j k) (hv : Γ ⊢[PRAAx] lt v (pw q k))
    (unit : Γ ⊢[PRAAx] digit q v j ≐ one)
    (ker : Γ ⊢[PRAAx] le one (inst2 K s (pairT v z))) :
    Γ ⊢[PRAAx] failed K q k s z ≐ one := by
  have span : Γ ⊢[PRAAx] lt (pairT j v) (bound q k) :=
    Common.lt_succ_of_le (pairT_mono (le_of_lt hj) (le_of_lt hv))
  have e : Γ ⊢[PRAAx] inst2 (probe K) (pairT j v) (pairT (pairT q k) (pairT s z)) ≐ zero := by
    refine (probe_at _ _ _ _ _ _).eqTrans ?_
    ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_penalty]
    unfold penalty
    exact (congrAdd (congrAdd hj hv) (congrAdd (Common.eqb_compl_zero_of_eq unit) ker)).eqTrans
      (by ipra_ring)
  have h := (search_found e span).andE₁
  unfold failed findPivot
  ipra_rw [eqb_zero_of_lt h,monus_zero]

theorem read_found {K : PTm 2} {q k s z : PTm n}
    (h : Γ ⊢[PRAAx] neg (failed K q k s z ≐ zero)) :
    let a := findPivot K q k s z
    let j := fstT a
    let v := sndT a
    Γ ⊢[PRAAx] lt j k ⋏ digit q v j ≐ one ⋏ lt v (pw q k) ⋏ le one (inst2 K s (pairT v z)) := by
  intro a j v
  have spec := search_spec (Γ := Γ) (f := probe K) (bound q k) zero (pairT (pairT q k) (pairT s z))
  have lt' : Γ ⊢[PRAAx] lt a (bound q k) := by
    refine .orE (lt_or_le a (bound q k)) .hyp0 (.botE _ (h.wk.impE ?_))
    exact Common.eqb_compl_zero_of_eq (le_antisymm spec.andE₁.wk .hyp0)
  have e := (probe_at K q k s z a).eqSymm.eqTrans (spec.andE₂.andE₁.impE lt')
  have bounds := Common.add_eq_zero_left e
  have hit := Common.add_eq_zero_right e
  exact .andI (Common.add_eq_zero_left bounds)
    (.andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left hit))
      (.andI (Common.add_eq_zero_right bounds) (Common.add_eq_zero_right hit)))

#print axioms found
#print axioms read_found

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
