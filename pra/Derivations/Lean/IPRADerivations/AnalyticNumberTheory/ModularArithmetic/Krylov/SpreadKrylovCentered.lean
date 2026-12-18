import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovJoin

/-! The reference frame within a fixed first-vector family
may vary with the last covector. Indexing the supplied reference
by its residue word ensures that it agrees when the last rows do. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseAt (W ρ : PTm 2) (p N z x : PTm n) := inst2 ρ (word W p N x) z

def centered (R Y : PTm 3) (b h d W ρ : PTm 2) (p N L r z x : PTm n) :=
  let s := baseAt W ρ p N z x
  fitted Y b h d p N L r s ⋏ relative R Y Y b b h d p N L r s x

def uniquePair (R : PTm 3) (W : PTm 2) (p N z B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    equalMod W (Syn.shift p) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift z))
      (pairT (var 0) (Syn.shift z)) ⟶
    sameMatrix R (Syn.shift p) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift z))
      (pairT (var 0) (Syn.shift z)) ⟶ Syn.shift i ≐ var 0)

ipra_subst baseAt
ipra_subst centered
ipra_subst uniquePair [Syn.subst_shift,Syn.shift_subst]

theorem same_relative (R Y : PTm 3) (b h d W ρ : PTm 2) (p r k z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] centered R Y b h d W ρ p (succ (r+r)+k) (r+r) r z x)
    (c : Γ ⊢[PRAAx] centered R Y b h d W ρ p (succ (r+r)+k) (r+r) r z y)
    (w : Γ ⊢[PRAAx] equalMod W p (succ (r+r)+k) x y)
    (e : Γ ⊢[PRAAx] record R b p r k x ≐ record R b p r k y) :
    Γ ⊢[PRAAx] sameMatrix R p (succ (r+r)+k) x y := by
  have right := c.andE₂
  have eq : Γ ⊢[PRAAx] baseAt W ρ p (succ (r+r)+k) z x ≐ baseAt W ρ p (succ (r+r)+k) z y :=
    congrInst2 ρ (word_congr _ _ _ _ _ hp w) (.eqRefl _)
  ipra_rw [← eq] at right using [subst_relative]
  exact relative_injective _ _ _ _ _ _ _ _ _ _ _ _ _ hp a.andE₁ a.andE₂ right e

theorem distinguish (R Y : PTm 3) (b h d W ρ : PTm 2) (p r k z B i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j B)
    (a : Γ ⊢[PRAAx] centered R Y b h d W ρ p (succ (r+r)+k) (r+r) r z (pairT i z))
    (c : Γ ⊢[PRAAx] centered R Y b h d W ρ p (succ (r+r)+k) (r+r) r z (pairT j z))
    (u : Γ ⊢[PRAAx] uniquePair R W p (succ (r+r)+k) z B i)
    (w : Γ ⊢[PRAAx] equalMod W p (succ (r+r)+k) (pairT i z) (pairT j z))
    (e : Γ ⊢[PRAAx] record R b p r k (pairT i z) ≐ record R b p r k (pairT j z)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have same := same_relative _ _ _ _ _ _ _ _ _ _ _ _ _ hp a c w e
  ipra_elim u at j with [hj,w,same] using [uniquePair,subst_equalMod,subst_sameMatrix]

#print axioms distinguish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
