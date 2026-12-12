import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDirection

/-! One table of q real weights controls all derivative means.
The cycle tests inspect only that table. At slope zero we allow
the full W², and at every other slope we charge only the error e. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def cycles (F G : PTm 2) (q W e x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ balanced F G (Syn.shift q) (var 0)
    (Syn.shift W*Syn.shift W*eqb (var 0) zero+Syn.shift e) (Syn.shift x))

ipra_subst cycles [subst_balanced,Syn.subst_shift,Syn.shift_subst]

theorem mean_bound (A : System) (F G : PTm 2) (W e h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (c : Γ ⊢[PRAAx] cycles F G (inst1 A.q x) W e x) :
    Γ ⊢[PRAAx] le (ap2 (sumF (A.lookup F)) (A.size x) (pairT h x))
      (ap2 (sumF (A.lookup G)) (A.size x) (pairT h x)+
        A.size x*W*W*inst2 A.flag h x+A.size x*e) := by
  let α := A.rate h (A.direction h x) x
  have ha : Γ ⊢[PRAAx] lt α (inst1 A.q x) := (div_mod_at (Common.pos_of_two_le hq)).andE₂
  have b : Γ ⊢[PRAAx] balanced F G (inst1 A.q x) α (W*W*eqb α zero+e) x := by
    ipra_elim c at α with [ha] using [cycles,subst_balanced]
  rw [flag_at]
  unfold size
  unfold α at b
  exact le_congr (.eqRefl _) (by ipra_ring) (A.mean_at F G h _ x _ hq b)

def pointwiseFit (A : System) (Z : Panel) (F G : PTm 2) (x e : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶
    fit (positive (add A.q A.d) Z) (negative (add A.q A.d) Z)
      (A.lookup F) (A.lookup G) (A.size (Syn.shift x)) (pairT (var 0) (Syn.shift x)) (Syn.shift e))

ipra_subst pointwiseFit [subst_size,subst_fit,Syn.subst_shift,Syn.shift_subst]

theorem affine_of_cycles (A : System) (Z : Panel) (F G : PTm 2) (W e x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (c : Γ ⊢[PRAAx] cycles F G (inst1 A.q x) W e x)
    (cells : Γ ⊢[PRAAx] A.pointwiseFit Z F G x e) :
    Γ ⊢[PRAAx] affine (add A.q A.d) A.flag (A.lookup F) (A.lookup G) Z
      (A.size x) x W e (A.size x*e) := by
  unfold affine
  ipra_enter [hh] with [hq,c] using [subst_size,subst_fit,subst_cycles,subst_inst1]
  exact .andI (cells.allOpen.wk.impE hh) (A.mean_bound F G _ _ _ _ hq c)

#print axioms affine_of_cycles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
