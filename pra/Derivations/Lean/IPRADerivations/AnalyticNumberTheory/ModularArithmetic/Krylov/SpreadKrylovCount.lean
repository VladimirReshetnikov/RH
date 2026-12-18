import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovLabel
import IPRADerivations.Core.Pigeonhole

/-! Cardinality of a fibre of covectors with prescribed evaluations.
The search producing a collision uses the literal output word on
a block of p^(L+1) indices per covector. Its codomain is bounded
for all inputs, including indices outside the given list. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def code (w A : PTm 2) : PTm 2 :=
  let X := var 1
  label w A (fstT (fstT X)) (sndT (fstT X)) (fstT (sndT X)) (sndT (sndT X)) (var 0)

theorem code_at (w A : PTm 2) (p N L z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (code w A) i (args p N L z) ≐ label w A p N L z i := by
  unfold args
  ipra_eval [code,subst_label]

theorem range (w A : PTm 2) (p N L z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Permutation.rangeAll (code w A) (pw p N) (args p N L z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp] using [subst_args]
  exact lt_congr (code_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (below _ _ _ _ hp)

def pairTest (w A v c : PTm 2) (p N L z i j : PTm n) :=
  shared w A v c p N L z (input p L z i) (input p L z j) ⋏ separate w p N L z i j

def atFirst (w A v c : PTm 2) (p N L z j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    pairTest w A v c (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift z) (var 0) (Syn.shift j))

def admissible (w A v c : PTm 2) (p N L z H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    atFirst w A v c (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift z) (var 0))

ipra_subst pairTest
ipra_subst atFirst [Syn.subst_shift,Syn.shift_subst]
ipra_subst admissible [Syn.subst_shift,Syn.shift_subst]

theorem tests (w A v c : PTm 2) (p N L z H i j : PTm n)
    (h : Γ ⊢[PRAAx] admissible w A v c p N L z H)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] pairTest w A v c p N L z i j := by
  have row : Γ ⊢[PRAAx] atFirst w A v c p N L z j := by
    ipra_elim h at j with [hj] using [admissible,subst_atFirst]
  ipra_elim row at i with [hi] using [atFirst,subst_pairTest]

theorem cardinality (w A v c : PTm 2) (p N L z H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z)
    (h : Γ ⊢[PRAAx] admissible w A v c p N L z H) :
    Γ ⊢[PRAAx] le H (pw p N) := by
  let i := phpI (code w A) (pw p N) (args p N L z)
  let j := phpJ (code w A) (pw p N) (args p N L z)
  ipra_rcases pigeonhole (range w A p N L z hp) as ⟨hi,hj,e⟩
  have eq : Γ ⊢[PRAAx] label w A p N L z i ≐ label w A p N L z j :=
    (code_at _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (code_at _ _ _ _ _ _ _))
  ipra_cases (lt_or_le (pw p N) H) as [large,done] with [hp,hd,hz,h,hi,hj,eq]
  · have ready := tests w A v c p N L z H i j h hi (lt_of_le_of_lt hj large)
    have ij := one_to_one w A v c p N L z i j hp hd hz ready.andE₁ ready.andE₂ eq
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)
  · exact done

theorem count (w A v c : PTm 2) (p L k z B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z)
    (h : Γ ⊢[PRAAx] admissible w A v c p (succ L+k) L z (pw p (succ L)*B)) :
    Γ ⊢[PRAAx] le B (pw p k) :=
  Common.mul_cancel_le (pw_one_le (le_trans Common.one_le_two hp) _)
    (le_congr (.eqRefl _) (pw_add _ _ _) (cardinality _ _ _ _ _ _ _ _ _ hp hd hz h))

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
