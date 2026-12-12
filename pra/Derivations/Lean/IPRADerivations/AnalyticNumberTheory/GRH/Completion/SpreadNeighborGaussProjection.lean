import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussLocal

/-! For a rank certificate it suffices that r selected coordinates
determine words in the radical. The set of coordinates can vary
with the conductor and channel. The packing has exactly q^r slots,
including the one empty code at r=0. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (A : System) (J : PTm 2) (h i x : PTm n) :=
  digit (inst1 A.q x) h (inst2 J i x)

def selected (A : System) (J : PTm 2) : PTm 2 :=
  A.coordinate J (fstT (var 1)) (var 0) (sndT (var 1))

def project (A : System) (J : PTm 2) (r : PTm 1) : PTm 2 :=
  packed (A.selected J) (inst1 r (var 1)) (pairT (var 0) (var 1)) (inst1 A.q (var 1))

def agree (A : System) (J : PTm 2) (r : PTm 1) (k h x : PTm n) :=
  Fm.all (lt (var 0) (inst1 r (Syn.shift x)) ⟶
    (A.coordinate J (Syn.shift k) (var 0) (Syn.shift x) ≐
      A.coordinate J (Syn.shift h) (var 0) (Syn.shift x)))

def determinesAt (A : System) (J : PTm 2) (r : PTm 1) (h x : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶
    A.radical (var 0) (Syn.shift x) ⟶ A.agree J r (var 0) (Syn.shift h) (Syn.shift x) ⟶
    (var 0 ≐ Syn.shift h))

def determines (A : System) (J : PTm 2) (r : PTm 1) (x : PTm n) :=
  Fm.all (lt (var 0) (A.size (Syn.shift x)) ⟶ A.radical (var 0) (Syn.shift x) ⟶
    A.determinesAt J r (var 0) (Syn.shift x))

ipra_subst coordinate [subst_digit]
ipra_subst agree [subst_coordinate,Syn.subst_shift,Syn.shift_subst]
ipra_subst determinesAt [subst_size,subst_radical,subst_agree,Syn.subst_shift,Syn.shift_subst]
ipra_subst determines [subst_size,subst_radical,subst_determinesAt,Syn.subst_shift,Syn.shift_subst]

theorem selected_at (A : System) (J : PTm 2) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (A.selected J) i (pairT h x) ≐ A.coordinate J h i x := by
  ipra_eval [selected,subst_coordinate]

theorem project_at (A : System) (J : PTm 2) (r : PTm 1) (h x : PTm n) :
    inst2 (A.project J r) h x = packed (A.selected J) (inst1 r x) (pairT h x) (inst1 A.q x) := by
  change Syn.subst ![h,x] (A.project J r) = _
  simp only [project,subst_packed,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem valid (A : System) (J : PTm 2) (r : PTm 1) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 r x)) ⟶
      lt (inst2 (A.selected J) (var 0) (Syn.shift (pairT h x))) (Syn.shift (inst1 A.q x))) := by
  ipra_enter [_hi] with [hq] using [subst_inst1]
  ipra_rw [selected_at]
  exact (div_mod_at (Common.pos_of_two_le hq)).andE₂

theorem project_read (A : System) (J : PTm 2) (r : PTm 1) (h i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] lt i (inst1 r x)) :
    Γ ⊢[PRAAx] digit (inst1 A.q x) (inst2 (A.project J r) h x) i ≐ A.coordinate J h i x := by
  rw [project_at]
  exact (packed_digit _ _ _ _ _ (A.valid J r h x hq) hi).eqTrans (A.selected_at J _ _ _)

theorem project_equal (A : System) (J : PTm 2) (r : PTm 1) (k h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (eq : Γ ⊢[PRAAx] inst2 (A.project J r) k x ≐ inst2 (A.project J r) h x) :
    Γ ⊢[PRAAx] A.agree J r k h x := by
  unfold agree
  ipra_enter [hi] with [hq,eq] using [subst_coordinate,subst_inst1]
  exact (A.project_read J r _ _ _ hq hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)).eqTrans
      (A.project_read J r _ _ _ hq hi))

theorem identify (A : System) (J : PTm 2) (r : PTm 1) (k h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (p : Γ ⊢[PRAAx] A.determinesAt J r h x)
    (hk : Γ ⊢[PRAAx] lt k (A.size x)) (rk : Γ ⊢[PRAAx] A.radical k x)
    (eq : Γ ⊢[PRAAx] inst2 (A.project J r) k x ≐ inst2 (A.project J r) h x) :
    Γ ⊢[PRAAx] k ≐ h := by
  have s := A.project_equal J r k h x hq eq
  ipra_elim p at k with [hk,rk,s] using [determinesAt,subst_size,subst_radical,subst_agree]

theorem projection (A : System) (J : PTm 2) (r : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (h : Γ ⊢[PRAAx] A.determines J r x) :
    Γ ⊢[PRAAx] A.separates (A.project J r) (pw (inst1 A.q x) (inst1 r x)) x := by
  unfold separates
  ipra_enter [hi,rad] with [hq] using [subst_size,subst_radical,subst_unique,subst_inst1]
  have p := (h.allOpen.wk2.impE hi).impE rad
  unfold Syn.shift at p
  refine .andI ?_ ?_
  · rw [project_at]
    exact packed_lt _ _ _ _ (A.valid J r _ _ hq)
  unfold unique
  ipra_enter [hk,rk,e] with [hq,p] using [subst_size,subst_radical,subst_inst1,subst_determinesAt]
  exact A.identify J r _ _ _ hq p hk rk e

theorem projected_test (A : System) (Z : Panel) (J F G : PTm 2) (K L r : PTm 1) (x : PTm n) :
    let q := inst1 A.q x
    let f := inst1 A.f x
    let d := inst1 A.d x
    let k := inst1 K x
    let b := inst1 L x
    let W := pointScale k f b d q
    (Γ ⊢[PRAAx] le two q) →
    (Γ ⊢[PRAAx] le q (succ k)) →
    (Γ ⊢[PRAAx] le (inst1 r x+(two*f+num 7)) d) →
    (Γ ⊢[PRAAx] A.determines J r x) →
    (Γ ⊢[PRAAx] cycles F G q W (b*W) x) →
    (Γ ⊢[PRAAx] tableFit Z F G q (b*W) x) →
    (Γ ⊢[PRAAx] (A.model Z K L).tests (pw q (f+num 3)) (common k f b d) x) := by
  intro q f d k b W hq cut gap det means cells
  exact A.local_test Z (A.project J r) F G K L x (inst1 r x)
    hq cut gap (A.projection J r x hq det) means cells

#print axioms projected_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
