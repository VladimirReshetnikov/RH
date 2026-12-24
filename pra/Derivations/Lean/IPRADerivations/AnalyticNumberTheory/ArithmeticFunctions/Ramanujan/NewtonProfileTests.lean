import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafInduction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonSignedLeaves

/-! # Reduction of a Newton row to positive tests of the moment sequence

One probe and a common sign suffice in each degree. The hypotheses
only test moments through h, where the degree is 2h+1 or 2h+2. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (times subst_times coord_move coord_swap)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial (coord_congr)
open LeanProofs.IPRA.Analysis.RationalOrderLaws (positive_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N h A S X Y : PTm n}

theorem test_factor (hn : Γ ⊢[PRAAx] le one N) (eq : Γ ⊢[PRAAx] times N S X ≐ Y)
    (p : Γ ⊢[PRAAx] test N A Y) :
    Γ ⊢[PRAAx] test N (times N A S) X :=
  positive_congr ((coord_congr (.eqRefl A) eq.eqSymm).eqTrans
    ((coord_move A S X (c := zero) hn).eqTrans (coord_swap A X S hn))) p

def profileTests (N h A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift h)) ⟶
    test (Syn.shift N) (Syn.shift A) (profile (Syn.shift N) (var 0)))
ipra_subst profileTests [Syn.subst_shift,Syn.shift_subst,subst_test,subst_profile]

theorem profile_at {j : PTm n} (p : Γ ⊢[PRAAx] profileTests N h A) (hj : Γ ⊢[PRAAx] le j h) :
    Γ ⊢[PRAAx] test N A (profile N j) := by
  have hj' := Order.lt_succ_of_le hj
  ipra_elim p at j with [hj'] using [profileTests,subst_test,subst_profile]

theorem positive_odd (hn : Γ ⊢[PRAAx] le two N) (p : Γ ⊢[PRAAx] profileTests N h A) :
    Γ ⊢[PRAAx] test N (times N A (signPower N (succ h))) (projected N (one + two*h)) := by
  refine positive_of_leaves hn (le_add_right _ _) ?_
  unfold leaves leafRow
  ipra_bind i _hi, r _hr with [hn,p] shifting [h] using
    [subst_profileTests,subst_times,subst_signPower,subst_leaf,subst_test]
  refine .impI ?_
  ipra_branch deg with [hn,p]
  exact test_factor (le_trans Common.one_le_two hn) (signed_odd hn deg)
    (profile_at p (Common.monus_le_self h' i))

theorem positive_even (hn : Γ ⊢[PRAAx] le two N)
    (p : Γ ⊢[PRAAx] profileTests N h (times N A (skew N))) :
    Γ ⊢[PRAAx] test N (times N A (signPower N (succ h))) (projected N (succ (one + two*h))) := by
  refine positive_of_leaves hn (Common.one_le_succ _) ?_
  unfold leaves leafRow
  ipra_bind i _hi, r _hr with [hn,p] shifting [N,A,h] using
    [subst_profileTests,subst_times,subst_signPower,subst_leaf,subst_test,subst_skew]
  refine .impI ?_
  ipra_branch deg with [hn,p]
  have h1 := le_trans Common.one_le_two hn
  refine test_factor h1 (signed_even hn deg) ?_
  exact positive_congr ((coord_move A' (skew N') (profile N' (monus h' i)) (c := zero) h1).eqTrans
    (coord_swap _ _ _ h1)).eqSymm (profile_at p (Common.monus_le_self h' i))

#print axioms test_factor
#print axioms profile_at
#print axioms positive_odd
#print axioms positive_even

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
