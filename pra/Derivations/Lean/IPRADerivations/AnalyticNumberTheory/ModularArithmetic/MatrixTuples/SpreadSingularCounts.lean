import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDensity

/-! Count the admissible basis changes for each term in the
dual average. A common support size multiplies the sum of the
individual counts. The averaging denominator is the number
of terms, including repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (perPlace subst_perPlace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Counts where
  U : PTm 3
  X : PTm 3
  R : PTm 3
  Y : PTm 3
  A : PTm 2
  b : PTm 2
  h : PTm 2
  d : PTm 2
  V : PTm 2
  S : PTm 2
  ρ : PTm 2
  v : PTm 2
  localSize : PTm 2
  size : PTm 2

namespace Counts

variable (c : Counts)

def basisTest (p r k s i z : PTm n) :=
  perPlace c.U c.X c.R c.Y c.A c.b c.h c.d c.V c.S c.ρ c.v c.localSize p r k (pairT i z) s ⋏
    le (inst2 c.size i z) (ap2 (prodF c.localSize) s (pairT i z))

def tests (p r k s D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    c.basisTest (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift s) (var 0) (Syn.shift z))

ipra_subst basisTest
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem aggregate (p r k s D z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    Γ ⊢[PRAAx] le (support p r k s * ap2 (sumF c.size) D z)
      (D * (survivors p (dimension r k) s * two)) := by
  ipra_sum_lin on D [hi] with [hp,hs] using [subst_support,subst_survivors,subst_dimension]
  have a := h.allOpen.wk.impE hi
  exact SpreadSingular.level _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs a.andE₁ a.andE₂

theorem aggregate_ratio (p r k s D z L : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p)) (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    Γ ⊢[PRAAx] le (L * support p r k s * ap2 (sumF c.size) D z)
      (D * (survivors p (dimension r k) s * (L+one))) := by
  ipra_sum_lin on D [hi] with [hp,hs] using [subst_support,subst_survivors,subst_dimension]
  have a := h.allOpen.wk.impE hi
  ipra_rw [mul_assoc]
  exact SpreadSingular.level_ratio _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs a.andE₁ a.andE₂

end Counts

#print axioms Counts.aggregate
#print axioms Counts.aggregate_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
