import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovCut

/-! Starting at coordinate zero, after t matrix applications
the leading coordinate is the product of the first t chain
entries. All other coordinates at that level or higher vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutAt (X : PTm 3) (h d : PTm 2) (p N z t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift t) (inst2 h (var 0) (Syn.shift z)) ⟶
    crossing X h d (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0) (Syn.shift t))

def flag (X : PTm 3) (h d : PTm 2) (p N L z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    inst2 h (var 0) (Syn.shift z) ≐ var 0 ⋏
    cutAt X h d (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0))

ipra_subst cutAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst flag [Syn.subst_shift,Syn.shift_subst]

theorem cross_row (X : PTm 3) (h d : PTm 2) (p N z t i : PTm n)
    (a : Γ ⊢[PRAAx] cutAt X h d p N z t)
    (hi : Γ ⊢[PRAAx] lt i N) (high : Γ ⊢[PRAAx] lt t (inst2 h i z)) :
    Γ ⊢[PRAAx] crossing X h d p N z i t := by
  ipra_elim a at i with [hi,high] using [cutAt,subst_crossing]

theorem raise (X : PTm 3) (v h d : PTm 2) (p N z t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t N)
    (a : Γ ⊢[PRAAx] inst2 h t z ≐ t ⋏ cutAt X h d p N z t)
    (b : Γ ⊢[PRAAx] leading v h d p N z t)
    (e : Γ ⊢[PRAAx] rightStep X v p N z (pairT t z) (pairT (succ t) z)) :
    Γ ⊢[PRAAx] leading v h d p N z (succ t) := by
  unfold leading
  ipra_enter [hi,high] with [hp,ht,a,b] using [subst_cutAt,subst_leading]
  have row := cross_row X _ _ _ _ _ _ _ a.andE₂ hi high
  have step := e.allOpen.wk2.impE hi
  simp only [Syn.shift,subst_pairT] at step
  exact step.eqTrans (at_level _ _ _ _ _ _ _ _ _ hp row b a.andE₁ ht)

theorem travel (X : PTm 3) (v h d : PTm 2) (p N L z t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z)
    (b : Γ ⊢[PRAAx] leading v h d p N z zero)
    (e : Γ ⊢[PRAAx] columns X v p N L z)
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] leading v h d p N z t := by
  ipra_binduct_upto t using [subst_leading]
  · exact b
  · ipra_step [ih,hi] with [hp,ht,hn] using [subst_leading]
    have early := lt_of_lt_of_le hi ht
    have row := a.allOpen.wk2.impE early
    ipra_scope i sh Δ shifting [L]
    have col := e.allOpen.wk2.impE (lt_of_lt_of_le early (le_add_right L' L'))
    exact raise X _ _ _ _ _ _ _ hp (lt_of_lt_of_le early (le_of_lt hn)) row ih col

#print axioms travel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
