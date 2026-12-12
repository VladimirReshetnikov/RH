import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueOrbit

/-! Weighted counts of stabilizers and of vanishing pairings.
The positive-type inequality is reduced to a natural inequality
between the sums of the credits and debits. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

open_ipra
open SpreadPositiveGram (matchesAt pairing subst_dot subst_entry)
open SpreadResidueGram (matrix gain loss)
open SpreadResidueReindex (form form_at cancel translations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atRow (V : ZB3) (p w D X Y : PTm 2) (G N q L g x u y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    relation V w D X Y (Syn.shift N) (Syn.shift q) (Syn.shift L) (Syn.shift g) (var 0)
      (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift u)))
      (Syn.shift x) (Syn.shift u) (Syn.shift y))

def certified (V : ZB3) (p w D X Y : PTm 2) (G N q L x u y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    atRow V p w D X Y (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift L) (var 0)
      (Syn.shift x) (Syn.shift u) (Syn.shift y))

ipra_subst atRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst certified [Syn.subst_shift,Syn.shift_subst]

theorem read (V : ZB3) (p w D X Y : PTm 2) (G N q L x u y g h : PTm n)
    (a : Γ ⊢[PRAAx] certified V p w D X Y G N q L x u y)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] relation V w D X Y N q L g h (inst2 p h (pairT g u)) x u y := by
  have r : Γ ⊢[PRAAx] atRow V p w D X Y G N q L g x u y := by
    ipra_elim a at g with [hg] using [certified,subst_atRow]
  ipra_elim r at h with [hh] using [atRow,subst_relation]

theorem paired (V : ZB3) (p w D X Y : PTm 2) (G N q R L x u y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] certified V p w D X Y G N q L x u y) :
    Γ ⊢[PRAAx] pairing V (matrix D X Y) (form p (credits w X Y) (debits w D X Y))
      G L (N*q) x (pairT R (pairT q y)) (pairT u (data N q R u y)) := by
  unfold pairing
  ipra_enter [hg] with [hq,a] using [SpreadPositiveGram.subst_matchesAt,subst_data,subst_certified]
  unfold matchesAt
  ipra_enter [hh] with [hq,a,hg] using [ZT.subst_eq,subst_entry,ZT.subst_mul,subst_dot,subst_data,subst_certified]
  apply ZT.derive
  rw [form_at]
  exact pair V w D X Y _ _ _ _ _ _ _ _ _ _ _ hq
    (read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hg hh)
    (read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hh hg)

theorem positive (V : ZB3) (p inv w D X Y : PTm 2) (G N q R L x u y : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] certified V p w D X Y G N q L x u y) :
    let v := data N q R u y
    let b := ap2 (sumF (debits w D X Y)) G v
    Γ ⊢[PRAAx] le (b+b) (ap2 (sumF (credits w X Y)) G v) :=
  cancel _ _ _ _ _ _ _ _ _ _ _ _ _ hG hL perm (paired _ _ _ _ _ _ _ _ _ R _ _ _ _ hq a)

#print axioms positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
