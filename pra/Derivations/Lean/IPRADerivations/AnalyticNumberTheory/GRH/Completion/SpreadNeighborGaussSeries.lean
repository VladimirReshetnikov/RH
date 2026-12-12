import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStationary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDensityTarget

/-! Use signed complete-sum panels to supply the conductor losses
in the weighted lower bound. A channel with nonnegative real part
needs no stationary-set estimate. In particular this permits zero
padding outside the primitive conductor channels. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Model where
  Z : Panel
  T : PTm 2
  V : PTm 2
  E : PTm 2
  volume : PTm 1
  scale : PTm 1
  error : PTm 1

namespace Model

def debit (A : Model) : PTm 2 :=
  let x := pairT (var 0) (var 1)
  loss A.Z (inst1 A.volume x) x

def tests (A : Model) (C H x : PTm n) :=
  let N := inst1 A.volume x
  let W := inst1 A.scale x
  let δ := inst1 A.error x
  (loss A.Z N x ≐ zero) ⋎
    (translations A.T A.V N x ⋏ derivative A.T A.E A.Z N x W δ ⋏
      le (two*C*C*ap2 (sumF A.E) N x) N ⋏ le (two*C*C*δ) (N*W*W) ⋏ le (N*W) H)

def channels (A : Model) (f q H x : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift f)) ⟶
    A.tests (pw (Syn.shift q) (Syn.shift f+num 3)) (Syn.shift H)
      (pairT (var 0) (pairT (Syn.shift q) (Syn.shift x))))

def conductors (A : Model) (f K H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    A.channels (Syn.shift f) (var 0+two) (Syn.shift H) (Syn.shift x))

ipra_subst tests [subst_loss,subst_translations,subst_derivative]
ipra_subst channels [subst_tests,Syn.subst_shift,Syn.shift_subst]
ipra_subst conductors [subst_channels,Syn.subst_shift,Syn.shift_subst]

theorem debit_at (A : Model) (r x : PTm n) :
    inst2 A.debit r x = loss A.Z (inst1 A.volume (pairT r x)) (pairT r x) := by
  change Syn.subst ![r,x] A.debit = _
  simp only [debit,subst_loss,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem channel_bound (A : Model) (C H x : PTm n)
    (h : Γ ⊢[PRAAx] A.tests C H x) :
    Γ ⊢[PRAAx] le (C*loss A.Z (inst1 A.volume x) x) H := by
  dsimp only [tests] at h
  ipra_rcases h as z | ⟨p,b,r,e,u⟩
  · ipra_rw [z,mul_zero] using [subst_loss]
    exact zero_le _
  · exact le_trans (stationary A.T A.V A.E A.Z _ _ _ _ _ p b r e) u

theorem row_bounds (A : Model) (f q H x : PTm n)
    (h : Γ ⊢[PRAAx] A.channels f q H x) :
    Γ ⊢[PRAAx] small A.debit f q H x := by
  unfold small pointwise
  ipra_enter [hr]
  rw [debit_at]
  exact A.channel_bound _ _ _ (h.allOpen.wk.impE hr)

theorem all_bounds (A : Model) (f K H x : PTm n)
    (h : Γ ⊢[PRAAx] A.conductors f K H x) :
    Γ ⊢[PRAAx] bounds A.debit f K H x := by
  unfold bounds
  ipra_enter [hi]
  exact A.row_bounds _ _ _ _ (h.allOpen.wk.impE hi)

theorem weighted_density (A : Model) (B : Program) (Q : PTm 2) (p i f x D a K H y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (localTests : Γ ⊢[PRAAx] A.conductors f K H y)
    (comparison : Γ ⊢[PRAAx] let U := mainTerm B p i f x D a
      le (two*(U*H)) (two*(weighted B Q i x*H)+two*(U*total A.debit f K y)+U*H)) :
    Γ ⊢[PRAAx] density B Q p i f x D a :=
  density_of_series B Q A.debit p i f x D a K H y hd hh (A.all_bounds f K H y localTests) comparison

#print axioms weighted_density

end Model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
