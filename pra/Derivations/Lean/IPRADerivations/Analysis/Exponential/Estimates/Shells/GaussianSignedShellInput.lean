import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellTerms

/-! # Arithmetic hypotheses for signed Gaussian shells

Only the length and time programs occur in the hypotheses. They can
be verified before specifying the sign table or computing the word.
The finite set of shells below the threshold has no growth condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedShell

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open GaussianShellDecay (decayF)
open GaussianShellTable (valid profile threshold address address_at)
open GaussianShellSeries (regularShells tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positive (b : PTm 2) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (inst2 b (var 0) (Syn.shift y)))

def growth (a b : PTm 2) (m y r c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le (Syn.shift r * Syn.shift r * inst2 b (var 0) (Syn.shift y))
      (Syn.shift c * inst2 a (var 0) (Syn.shift y)))

def row (len a b : PTm 2) (r x N c : PTm n) : Fm PTm n :=
  positive b (inst2 len r x) (pairT r x) ⋏
    (le (fstT x) r ⟶ (le (inst2 len r x) (pw (succ (two*r)) N) ⋏
      growth a b (inst2 len r x) (pairT r x) r c))

def input (len a b : PTm 2) (x N c : PTm n) : Fm PTm n :=
  le one c ⋏ (le (threshold N zero c) (fstT x) ⋏
    .all (row len a b (var 0) (Syn.shift x) (Syn.shift N) (Syn.shift c)))

ipra_subst positive [Syn.subst_shift,Syn.shift_subst]
ipra_subst growth [Syn.subst_shift,Syn.shift_subst]
ipra_subst row
ipra_subst input [Syn.subst_shift,Syn.shift_subst]

theorem input_at (len a b : PTm 2) (r x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) : Γ ⊢[PRAAx] row len a b r x N c := by
  ipra_elim h.andE₂.andE₂ at r using [subst_row]

theorem valid_row (B : PTm 3) (len a b : PTm 2) (r x m : PTm n)
    (h : Γ ⊢[PRAAx] positive b m (pairT r x)) :
    Γ ⊢[PRAAx] valid one (weight B len one decayF (GaussianShellDecay.data a b)) b m (pairT r x) := by
  ipra_enter [hi]
  refine .andI ?_ ?_
  · simpa only [Syn.shift,subst_pairT] using h.allOpen.wk.impE hi
  simpa [Syn.shift,inst2,one] using
    weight_bound (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
      B len one decayF (GaussianShellDecay.data a b) (Syn.shift r) (var 0) (Syn.shift x)

theorem profile_row (a b w : PTm 2) (m y r c : PTm n)
    (h : Γ ⊢[PRAAx] growth a b m y r c) :
    Γ ⊢[PRAAx] profile one w a b m y r zero c := by
  ipra_enter [hi]
  refine .andI ?_ (.orI₁ (h.allOpen.wk.impE hi))
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  exact le_congr (.eqRefl _) (pw_zero _).eqSymm (le_refl one)

def rationalShell (B : PTm 3) (len a b : PTm 2) :=
  GaussianShellTable.shellF one (weight B len one decayF (GaussianShellDecay.data a b)) a b

theorem regular_shells (B : PTm 3) (len a b : PTm 2) (x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) :
    Γ ⊢[PRAAx] regularShells (rationalShell B len a b) (address len) x := by
  refine .allI ?_
  rw [address_at]
  exact GaussianShellTable.regular _ _ _ _ _ _
    (valid_row B len a b _ _ _ h.andE₂.andE₂.allOpen.andE₁)

theorem row_bound (B : PTm 3) (len a b : PTm 2) (r p x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) (hr : Γ ⊢[PRAAx] le (fstT x) r) :
    Γ ⊢[PRAAx] bounded (ap2 (rationalShell B len a b) p
      (inst2 (address len) r x)) one (unit r) := by
  rw [address_at]
  have cert := input_at len a b r x N c h
  have size := cert.andE₂.impE hr
  exact GaussianShellTable.sample_bound _ _ _ _ _ _ N zero r c p h.andE₁
    (le_trans h.andE₂.andE₁ hr) size.andE₁ (valid_row B len a b _ _ _ cert.andE₁)
    (profile_row _ _ _ _ _ _ _ size.andE₂)

theorem geometric (B : PTm 3) (len a b : PTm 2) (x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) :
    Γ ⊢[PRAAx] tail (rationalShell B len a b) (address len) (fstT x) x := by
  ipra_enter [hr,_hp] with [h] using [subst_fstT]
  exact row_bound B len a b (var 1) (var 0) _ _ _ h hr

#print axioms input_at
#print axioms valid_row
#print axioms profile_row
#print axioms regular_shells
#print axioms row_bound
#print axioms geometric

end LeanProofs.IPRA.Analysis.GaussianSignedShell
