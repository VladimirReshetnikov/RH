import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTag

/-! A list of distinct tuples, each with one designated
singular matrix and a normalized kernel vector. The two
programs L and T supply its place and pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def uniqueAt (A : PTm 3) (p N s z D i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    sameTuple A (Syn.shift p) (Syn.shift N) (Syn.shift s)
      (pairT (Syn.shift i) (Syn.shift z)) (pairT (var 0) (Syn.shift z)) ⟶ Syn.shift i ≐ var 0)

def member (A : PTm 3) (v L T : PTm 2) (p N s z D i : PTm n) :=
  lt (inst2 L i z) s ⋏ witness A v p N (pairT (inst2 L i z) (pairT i z)) (inst2 T i z) ⋏
    uniqueAt A p N s z D i

def badList (A : PTm 3) (v L T : PTm 2) (p N s z D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    member A v L T (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift z) (Syn.shift D) (var 0))

ipra_subst uniqueAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst member
ipra_subst badList [Syn.subst_shift,Syn.shift_subst]

theorem member_at (A : PTm 3) (v L T : PTm 2) (p N s z D i : PTm n)
    (l : Γ ⊢[PRAAx] badList A v L T p N s z D)
    (hi : Γ ⊢[PRAAx] lt i D) : Γ ⊢[PRAAx] member A v L T p N s z D i := by
  ipra_elim l at i with [hi] using [badList,subst_member]

def test (A : PTm 3) (v L T : PTm 2) (p m s z i : PTm n) :=
  let j := quo i (pred p)
  tagged A v p m s (pairT j z) (inst2 L j z) (inst2 T j z) (rem i (pred p))

ipra_subst test [quo,rem,subst_ap2]

theorem test_injective (A : PTm 3) (v L T : PTm 2) (p m s z D i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] badList A v L T p (succ m) s z D)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (pred p*D))
    (e : Γ ⊢[PRAAx] test A v L T p m s z i ≐ test A v L T p m s z j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have pos := Common.pos_of_one_le (Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le hp) hp))
  have fi := Division.quo_lt_of_lt_mul pos (lt_of_lt_of_le hi (le_of_lt hj))
  have fj := Division.quo_lt_of_lt_mul pos hj
  have first := member_at A v L T _ _ _ _ _ _ l fi
  unfold member at first
  ipra_rcases first as ⟨li,wi,uniq⟩
  have second := member_at A v L T _ _ _ _ _ _ l fj
  have di := div_mod_at (x := i) pos
  have dj := div_mod_at (x := j) pos
  ipra_rcases untag A v p m s _ _ _ _ _ _ _ _ hp li second.andE₁ di.andE₂ dj.andE₂
    wi second.andE₂.andE₁ e as ⟨digit,same⟩
  have qeq : Γ ⊢[PRAAx] quo i (pred p) ≐ quo j (pred p) := by
    ipra_elim uniq at (quo j (pred p)) with [fj,same] using [uniqueAt,subst_sameTuple]
  exact di.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) qeq) digit).eqTrans dj.andE₁.eqSymm)

#print axioms test_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
