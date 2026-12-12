import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTransports
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassSquare

/-! Orientation replication preserves the previous mass bound.
Cancel the common order denominator before applying the degree
allowance, so the analytic density demand and rank reserve do not
change. The geometric input is now SpreadNeighborCharts.ready
on the original table, with the label allowed to depend on each
orientation of a marked complement. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBound

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassOrbit (Classes marked mass marked_at)
open SpreadMassNeighbors (degree shellScale)
open SpreadMassClocks (top bottom)
open SpreadNeighborOrientation (expand raw_at times_at)
open SpreadNeighborCharts (ready)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source (C : Classes) (W : PTm 2) (J K x : PTm n) :
    Γ ⊢[PRAAx] mass (expand C W).source J (pairT K x) ≐ K*mass C.source J x := by
  apply sum_scale_bounded
  ipra_enter [hj]
  exact times_at _ _ _ _

theorem ambient (C : Classes) (W : PTm 2) (N K x : PTm n) :
    Γ ⊢[PRAAx] mass (marked (expand C W)) N (pairT K x) ≐ K*mass (marked C) N x := by
  apply sum_scale_bounded
  ipra_enter [ht]
  rw [marked_at,marked_at]
  simp only [expand]
  ipra_rw [raw_at,times_at]
  ipra_ring

theorem double_count (C : Classes) (W : PTm 2) (N J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (charts : Γ ⊢[PRAAx] ready C W N J K x) :
    Γ ⊢[PRAAx] le (mass (marked C) N x) (mass C.source J x) := by
  have orbits := SpreadNeighborTransports.valid _ _ _ _ _ _ hK charts
  exact Common.mul_cancel_le hK (le_congr (ambient C W N K x) (source C W J K x)
    (SpreadMassOrbit.double_count _ _ _ _ orbits))

theorem shell_upper (C : Classes) (W base : PTm 2) (N J K x y p i f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p) (hK : Γ ⊢[PRAAx] le one K)
    (charts : Γ ⊢[PRAAx] ready C W N (J*degree p i f) K x)
    (read : Γ ⊢[PRAAx] SpreadMassSquare.copies C base J (degree p i f) x y) :
    Γ ⊢[PRAAx] le (mass (marked C) N x) (two*shellScale p i f*mass base J y) :=
  le_trans (double_count _ _ _ _ _ _ hK charts)
    (le_trans (SpreadMassSquare.repeated C base J _ x y (SpreadMassNeighbors.positive _ _ _) read)
      (mul_le_mul_right _ (SpreadMassNeighbors.allowance p i f hp hi room)))

theorem estimate (C : Classes) (W base : PTm 2) (N J K x y p D f i Z R L a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p) (hK : Γ ⊢[PRAAx] le one K)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le one Z) (half : Γ ⊢[PRAAx] le R (two*Z))
    (charts : Γ ⊢[PRAAx] ready C W N (J*degree p i f) K x)
    (read : Γ ⊢[PRAAx] SpreadMassSquare.copies C base J (degree p i f) x y)
    (density : Γ ⊢[PRAAx] SpreadMassSquare.shell C N x p D f i Z R a) :
    Γ ⊢[PRAAx] SpreadMassStep.bound (num 4*mass base J y) (mass C.ambient N x)
      (top D f L a) (bottom L a) (f*succ i) (pw (fact i) f) := by
  have e := shell_upper C W base N J K x y p i f hp hi room hK charts read
  have transfer : Γ ⊢[PRAAx] le (two*mass (marked C) N x) (num 4*mass base J y*shellScale p i f) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two e)
  have bound := SpreadMassFormula.cleared _ _ _ _ _ L _ _ _ _ _ hf hd hz half transfer density
  have pos : Γ ⊢[PRAAx] le one (shellScale p i f) := pw_one_le (le_trans Common.one_le_two hp) _
  apply Common.mul_cancel_le pos
  unfold top bottom
  exact le_congr (by ipra_ring) (by ipra_ring) bound

#print axioms double_count
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBound
