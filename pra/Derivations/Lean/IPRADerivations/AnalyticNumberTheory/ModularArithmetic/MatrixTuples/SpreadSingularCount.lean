import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularList

/-! The singular part costs at most s/(p−1) of the
ambient volume. When s is zero even one item would supply
a position below zero, so the same bound holds. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (A : PTm 3) (v L T : PTm 2) : PTm 2 :=
  let x := var 1
  test A v L T (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (var 0)

theorem test_at (A : PTm 3) (v L T : PTm 2) (p m s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body A v L T) i (args p m s z) ≐ test A v L T p m s z i := by
  unfold args
  ipra_eval [body,subst_test]

theorem test_range (A : PTm 3) (v L T : PTm 2) (p m s z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] Permutation.rangeAll (body A v L T) (volume p (succ m) s*s) (args p m s z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp,hs] using [subst_args,subst_volume]
  exact lt_congr (test_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (tagged_lt _ _ _ _ _ _ _ _ _ hp hs)

theorem count_pos (A : PTm 3) (v L T : PTm 2) (p m s z D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le one s)
    (l : Γ ⊢[PRAAx] badList A v L T p (succ m) s z D) :
    Γ ⊢[PRAAx] le (pred p*D) (volume p (succ m) s*s) := by
  let i := phpI (body A v L T) (volume p (succ m) s*s) (args p m s z)
  let j := phpJ (body A v L T) (volume p (succ m) s*s) (args p m s z)
  ipra_rcases pigeonhole (test_range A v L T p m s z hp hs) as ⟨hi,hj,e⟩
  have eq : Γ ⊢[PRAAx] test A v L T p m s z i ≐ test A v L T p m s z j :=
    (test_at _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (test_at _ _ _ _ _ _ _ _ _))
  ipra_cases (lt_or_le (volume p (succ m) s*s) (pred p*D)) as [large,done] with [hp,l,hi,hj,eq]
  · have ij := test_injective A v L T _ _ _ _ _ i j hp l hi (lt_of_le_of_lt hj large) eq
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)
  · exact done

theorem count (A : PTm 3) (v L T : PTm 2) (p m s z D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] badList A v L T p (succ m) s z D) :
    Γ ⊢[PRAAx] le (pred p*D) (s*volume p (succ m) s) := by
  ipra_cases (lt_or_le zero D) as [nonempty,empty] with [hp,l]
  · have mark := (member_at A v L T _ _ _ _ _ _ l nonempty).andE₁
    have hs := le_trans (Common.one_le_succ _) mark
    exact le_congr (.eqRefl _) (mul_comm _ _) (count_pos A v L T _ _ _ _ _ hp hs l)
  · ipra_rw [le_antisymm empty (zero_le D),mul_zero]
    exact zero_le _

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
