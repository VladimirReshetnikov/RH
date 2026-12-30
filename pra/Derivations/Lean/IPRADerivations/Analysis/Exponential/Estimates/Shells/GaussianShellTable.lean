import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianWeightedDecay
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellSeries

/-! # Finite shells given by a table of rational inputs

Each row specifies a weight w with natural cap A and a nonnegative
time a/b. Its contribution is the product of w with the squared
modulus of the exponential sampler. An off-shell row may be padded
by a zero weight, with no lower bound on its time. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellTable

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedFiniteSumFamily (body term_at)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianShellBudget (rate)
open GaussianShellDecay (weightedF weightedData weighted_fast shell_bound sum_le termBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (A w a b : PTm 2) : PTm 2 := weightedData A w a b
def shellF (A w a b : PTm 2) := GaussianNamedFiniteSumFamily.nameF weightedF (entry A w a b)

def valid (A w b : PTm 2) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (le one (inst2 b (var 0) (Syn.shift y)) ⋏
      bounded (inst2 w (var 0) (Syn.shift y)) (inst2 A (var 0) (Syn.shift y)) one))

def profile (A w a b : PTm 2) (m y r d c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (le (inst2 A (var 0) (Syn.shift y)) (pw (succ (two * Syn.shift r)) (Syn.shift d)) ⋏
      (le (Syn.shift r * Syn.shift r * inst2 b (var 0) (Syn.shift y))
        (Syn.shift c * inst2 a (var 0) (Syn.shift y)) ⋎
        bounded (inst2 w (var 0) (Syn.shift y)) zero one)))

ipra_subst valid [Syn.subst_shift,Syn.shift_subst]
ipra_subst profile [Syn.subst_shift,Syn.shift_subst]

theorem entry_at (A w a b : PTm 2) (j y : PTm n) :
    inst2 (entry A w a b) j y =
      weightedData (inst2 A j y) (inst2 w j y) (inst2 a j y) (inst2 b j y) := by
  simp only [entry,inst2,GaussianShellDecay.subst_weightedData]

theorem regular (A w a b : PTm 2) (m y : PTm n) (h : Γ ⊢[PRAAx] valid A w b m y) :
    Γ ⊢[PRAAx] pointCN (shellF A w a b) (pairT m y) := by
  refine GaussianNamedFiniteSumFamily.regular _ _ _ _ ?_
  ipra_enter [hi]
  rw [entry_at]
  have row := h.allOpen.wk.impE hi
  exact weighted_fast _ _ _ _ row.andE₁ row.andE₂

theorem term_bound (A w a b : PTm 2) (m y N d r c k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le (c * (two * (N+d) + one)) r)
    (h : Γ ⊢[PRAAx] valid A w b m y) (hp : Γ ⊢[PRAAx] profile A w a b m y r d c) :
    Γ ⊢[PRAAx] termBound (body weightedF (entry A w a b)) m (pairT k y) N d r := by
  ipra_enter [hi] with [c' := hc, r' := hr]
  let sh (x : PTm n) := Syn.shift x
  let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
  have row := h.allOpen.wk.impE hi
  have size := hp.allOpen.wk.impE hi
  have e := term_at (Γ := Δ) weightedF (entry A w a b) (var 0) (sh k) (sh y)
  rw [entry_at] at e
  have raw := shell_bound (sh k) _ _ _ _ _ _ _ row.andE₁ row.andE₂ c' r' size.andE₂
  simpa [Syn.shift,sh,Δ,one,two] using
    bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_same (unit_positive _) size.andE₁ raw)

theorem sample_bound (A w a b : PTm 2) (m y N d r c p : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le (c * (two * (N+d) + one)) r)
    (hm : Γ ⊢[PRAAx] le m (pw (succ (two * r)) N))
    (h : Γ ⊢[PRAAx] valid A w b m y) (hp : Γ ⊢[PRAAx] profile A w a b m y r d c) :
    Γ ⊢[PRAAx] bounded (ap2 (shellF A w a b) p (pairT m y)) one (unit r) :=
  bound_congr (GaussianNamedFiniteSumFamily.sample_at weightedF (entry A w a b) p m y).eqSymm
    (.eqRefl _) (.eqRefl _) (sum_le _ _ _ N d r hm
      (term_bound A w a b m y N d r c _ hc hr h hp))

#print axioms entry_at
#print axioms regular
#print axioms term_bound
#print axioms sample_bound

end LeanProofs.IPRA.Analysis.GaussianShellTable
