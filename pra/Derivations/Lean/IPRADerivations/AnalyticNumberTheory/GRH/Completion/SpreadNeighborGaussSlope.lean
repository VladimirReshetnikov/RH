import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussEquation

/-! Specialize the cycle comparison to the true derivative of the
simultaneous quadratic phase. Only the slope modulo the conductor
is needed in the one-dimensional cycle test. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure System where
  T : PTm 2
  V : PTm 2
  q : PTm 1
  d : PTm 1
  f : PTm 1
  r : PTm 1
  z : PTm 1

namespace System

def offset (A : System) (h i x : PTm n) :=
  delta A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x) (inst1 A.r x) h i (inst1 A.z x)

def rate (A : System) (h u x : PTm n) :=
  rem (polar A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x)
    (inst1 A.r x) h u (inst1 A.z x)) (inst1 A.q x)

def intercept (A : System) : PTm 2 := A.offset (fstT (var 1)) (var 0) (sndT (var 1))

def lookup (A : System) (F : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  inst2 F (rem (inst2 A.intercept (var 0) (var 1)) (inst1 A.q x)) x

ipra_subst offset [subst_delta]
ipra_subst rate [subst_polar]

theorem intercept_at (A : System) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 A.intercept i (pairT h x) ≐ A.offset h i x := by
  ipra_eval [intercept,subst_offset]

theorem lookup_at (A : System) (F : PTm 2) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (A.lookup F) i (pairT h x) ≐
      inst2 F (rem (inst2 A.intercept i (pairT h x)) (inst1 A.q x)) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT h x] (A.lookup F) ≐ _
  simp only [lookup,subst_inst2,subst_inst1,subst_ap2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair] using [subst_inst1]

theorem shift (A : System) (h u i x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] rem (inst2 A.intercept (vector (inst1 A.q x) (inst1 A.d x) one i u)
      (pairT h x)) (inst1 A.q x) ≐
      rem (inst2 A.intercept i (pairT h x)+A.rate h u x) (inst1 A.q x) := by
  have p := Common.pos_of_two_le hq
  refine (congrAp2 remF (A.intercept_at _ _ _) (.eqRefl _)).eqTrans
    ((second_difference A.T _ _ _ _ _ _ _ _ hq).eqTrans ?_)
  exact rem_add_congr p (congrAp2 remF (A.intercept_at _ _ _).eqSymm (.eqRefl _))
    (rem_rem' _ p).eqSymm

theorem is_slope (A : System) (h u x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] slope A.intercept (inst1 A.q x) (inst1 A.d x) u (A.rate h u x) (pairT h x) := by
  unfold slope
  ipra_enter [_hi] with [hq] using [subst_rate,subst_inst1,subst_vector]
  exact A.shift _ _ _ _ hq

theorem initial (A : System) (F : PTm 2) (h α x : PTm n) :
    Γ ⊢[PRAAx] column A.intercept F (inst1 A.q x) (inst1 A.d x) α zero (pairT h x) x ≐
      ap2 (sumF (A.lookup F)) (pw (inst1 A.q x) (inst1 A.d x)) (pairT h x) := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_orbitData,subst_inst1]
  refine (column_at A.intercept F _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (A.lookup_at F _ _ _).eqSymm)
  exact congrInst2 F (congrAp2 remF (by ipra_ring) (.eqRefl _)) (.eqRefl _)

theorem mean_at (A : System) (F G : PTm 2) (h u x H : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (b : Γ ⊢[PRAAx] balanced F G (inst1 A.q x) (A.rate h u x) H x) :
    Γ ⊢[PRAAx] let N := pw (inst1 A.q x) (inst1 A.d x)
      le (ap2 (sumF (A.lookup F)) N (pairT h x))
        (ap2 (sumF (A.lookup G)) N (pairT h x)+N*H) :=
  le_congr (A.initial F _ _ _) (congrAdd (A.initial G _ _ _) (.eqRefl _))
    (mean A.intercept F G _ _ u _ H _ _ hq (A.is_slope h u x hq) b)

#print axioms mean_at

end System

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
