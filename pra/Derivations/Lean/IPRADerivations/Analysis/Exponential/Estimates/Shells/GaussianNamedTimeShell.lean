import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeEntries

/-! # A signed Gaussian shell with named real times

The bound 2^(-r) holds at every observation of the shell once each
time certificate pays for the volume of the enclosing box. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTimeShell

open_ipra

open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedTime (data decayF)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianShellBudget (rate)
open GaussianShellDecay (termBound sum_le)
open GaussianSignedShell (entry terms shellF weight weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def growth (J : PTm 2) (m y N r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le (rate (Syn.shift N) (Syn.shift r)) (inst2 J (var 0) (Syn.shift y)))

def signs (B : PTm 3) (f : PR 2) (len U t : PTm 2) :=
  weight B len one (decayF f) (data U t)
def shell (B : PTm 3) (f : PR 2) (len U t : PTm 2) :=
  shellF one (signs B f len U t) (decayF f) (data U t)

ipra_subst growth [Syn.subst_shift,Syn.shift_subst]

theorem growth_at (J : PTm 2) (m y N r j : PTm n)
    (h : Γ ⊢[PRAAx] growth J m y N r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (rate (N+zero) r) (inst2 J j y) := by
  have e : Γ ⊢[PRAAx] rate N r ≐ rate (N+zero) r := by
    ipra_congr (rate (var 0) (var 1) : PTm 2) with [(add_zero N).eqSymm,.eqRefl r]
  refine le_congr e (.eqRefl _) ?_
  ipra_elim h at j with [hj] using [growth,GaussianShellBudget.subst_rate]

theorem shell_regular (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (m r x : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m (pairT r x)) :
    Γ ⊢[PRAAx] pointCN (shell B f len U t) (pairT m (pairT r x)) := by
  refine GaussianNamedFiniteSumFamily.regular _ _ _ _ ?_
  ipra_enter [hj] with [h] using [subst_pairT]
  exact entry_regular f U t J (signs B f len U t) _ _ (var 0) h hj
    (weight_bound B len one _ _ _ _ _)

theorem terms_bound (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (m r x N p : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m (pairT r x))
    (hg : Γ ⊢[PRAAx] growth J m (pairT r x) N r) :
    Γ ⊢[PRAAx] termBound (terms one (signs B f len U t) (decayF f) (data U t))
      m (pairT p (pairT r x)) N zero r := by
  ipra_enter [hj] with [h,hg] using [subst_pairT,GaussianShellBudget.subst_rate,
    GaussianCoefficientNameBounds.subst_unit]
  have raw := entry_bound f U t J (signs B f len U t) _ _ (var 0) (Syn.shift p) _ h hj
    (weight_bound B len one _ _ _ _ _) (growth_at _ _ _ _ _ _ hg hj)
  exact bound_congr (.eqRefl _) (pw_zero _).eqSymm (.eqRefl _) raw

theorem shell_bound (B : PTm 3) (f : PR 2) (len U t J : PTm 2) (m r x N p : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m (pairT r x))
    (hm : Γ ⊢[PRAAx] le m (pw (succ (two*r)) N))
    (hg : Γ ⊢[PRAAx] growth J m (pairT r x) N r) :
    Γ ⊢[PRAAx] bounded (ap2 (shell B f len U t) p (pairT m (pairT r x))) one (unit r) :=
  bound_congr (GaussianNamedFiniteSumFamily.sample_at (GaussianWeightedSquare.nameF (decayF f))
    (entry one (signs B f len U t) (data U t)) p m (pairT r x)).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_le _ _ _ N zero r hm (terms_bound B f len U t J m r x N _ h hg))

#print axioms growth_at
#print axioms shell_regular
#print axioms terms_bound
#print axioms shell_bound

end LeanProofs.IPRA.Analysis.GaussianNamedTimeShell
