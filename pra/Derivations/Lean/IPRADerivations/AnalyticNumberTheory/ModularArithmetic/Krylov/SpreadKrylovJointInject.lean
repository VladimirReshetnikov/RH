import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovCentered

/-! Recover the list and probe indices from a collision.
Only pairs with the same last covector need distinct relative
matrices. All the moments are evaluated on one common orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jointMember (R Y : PTm 3) (b h d W ρ v c : PTm 2) (p N L r z B i : PTm n) :=
  observed W v c p N L z i ⋏ centered R Y b h d W ρ p N L r z (pairT i z) ⋏ uniquePair R W p N z B i

def jointList (R Y : PTm 3) (b h d W ρ v c : PTm 2) (p N L r z B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶ jointMember R Y b h d W ρ v c (Syn.shift p) (Syn.shift N)
    (Syn.shift L) (Syn.shift r) (Syn.shift z) (Syn.shift B) (var 0))

ipra_subst jointMember
ipra_subst jointList [Syn.subst_shift,Syn.shift_subst]

theorem joint_member (R Y : PTm 3) (b h d W ρ v c : PTm 2) (p N L r z B i : PTm n)
    (l : Γ ⊢[PRAAx] jointList R Y b h d W ρ v c p N L r z B) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] jointMember R Y b h d W ρ v c p N L r z B i := by
  ipra_elim l at i with [hi] using [jointList,subst_jointMember]

theorem share (X : PTm 3) (W A v c : PTm 2) (p N L z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hc : Γ ⊢[PRAAx] moments A v c p N L z)
    (a : Γ ⊢[PRAAx] observed W v c p N L z (quo i (pw p (succ L))))
    (g : Γ ⊢[PRAAx] observed W v c p N L z (quo j (pw p (succ L)))) :
    Γ ⊢[PRAAx] shared (repeated W) A v c p N L z (input p L z i) (input p L z j) := by
  unfold shared
  ipra_enter [ht] with [hp,hA,hv,hc,a,g] using [subst_reverseRows,subst_columns,subst_moments,
    subst_observed,subst_dot,subst_input]
  have fit := Order.le_of_lt_succ ht
  exact .andI (read X _ _ _ _ _ _ _ _ hp fit hA hv hc)
    ((repeated_value _ _ _ _ _ _ _ _ _ a fit).eqTrans (repeated_value _ _ _ _ _ _ _ _ _ g fit).eqSymm)

theorem joint_injective (X R Y : PTm 3) (A b h d W ρ v c : PTm 2) (p r k z B i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let L := r+r
    let N := succ L+k
    (Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one) → (Γ ⊢[PRAAx] vanishes c L z) →
    (Γ ⊢[PRAAx] reverseRows X A p N L z) → (Γ ⊢[PRAAx] columns X v p N L z) →
    (Γ ⊢[PRAAx] moments A v c p N L z) → (Γ ⊢[PRAAx] jointList R Y b h d W ρ v c p N L r z B) →
    (Γ ⊢[PRAAx] lt i j) → (Γ ⊢[PRAAx] lt j (pw p (succ L)*B)) →
    (Γ ⊢[PRAAx] joint R b W A p r k z i ≐ joint R b W A p r k z j) → (Γ ⊢[PRAAx] i ≐ j) := by
  intro L N unit hz hA hv hc l hi hj e
  have hd := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) (succ L))
  have fi := Division.quo_lt_of_lt_mul hd (lt_of_lt_of_le hi (le_of_lt hj))
  have fj := Division.quo_lt_of_lt_mul hd hj
  have a := joint_member _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l fi
  have g := joint_member _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l fj
  have same := unjoin _ _ _ _ _ _ _ _ _ _ hp e
  have overlap := share X W A v c p N L z i j hp hA hv hc a.andE₁ g.andE₁
  refine one_to_one _ _ _ _ _ _ _ _ _ _ hp unit hz overlap (.impI ?_) same.andE₂
  exact distinguish R Y b h d W ρ p r k z B _ _ hp.wk fj.wk a.andE₂.andE₁.wk g.andE₂.andE₁.wk
    a.andE₂.andE₂.wk (repeated_eq W p N L z i j .hyp0) same.andE₁.wk

#print axioms joint_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
