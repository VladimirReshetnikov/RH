import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovComplement

/-! In coordinates relative to a fixed reference frame, two
readers with the same record coincide on every matrix entry.
The common orbit belongs to the reference frame. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reader (U Y : PTm 3) (v b h d : PTm 2) (p N L r z x : PTm n) :=
  fitted Y b h d p N L r x ⋏ coordinates U v b p N L z x ⋏ zeroBlock U p N L r x

def sameMatrix (U : PTm 3) (p N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    equalMod (rowB U) (Syn.shift p) (Syn.shift N)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

ipra_subst reader
ipra_subst sameMatrix [Syn.subst_shift,Syn.shift_subst]

theorem observe_row (U : PTm 3) (v b : PTm 2) (p N L z x i j : PTm n)
    (a : Γ ⊢[PRAAx] coordinates U v b p N L z x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] rem (inst2 b i (pairT j x)) p ≐ rem (dot (rowB U) v N (pairT i x) (pairT j z)) p := by
  have step := coords_at _ _ _ _ _ _ _ _ _ a (le_trans hj (le_add_right L L))
  ipra_elim step at i with [hi] using [image,subst_dot]

theorem same_tests (U Y : PTm 3) (v b h d : PTm 2) (p r k z x y i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k))
    (a : Γ ⊢[PRAAx] reader U Y v b h d p (succ (r+r)+k) (r+r) r z x)
    (c : Γ ⊢[PRAAx] reader U Y v b h d p (succ (r+r)+k) (r+r) r z y)
    (d₀ : Γ ⊢[PRAAx] equalMod d p (r+r) x y)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] sameTests (rowB U) v p (succ (r+r)+k) (r+r) z (pairT i x) (pairT i y) := by
  unfold sameTests
  ipra_enter [hj] with [hp,hi,a,c,d₀,e] using [subst_reader,subst_equalMod,subst_record,subst_dot]
  have fit := Order.le_of_lt_succ hj
  have hxy := orbit_readback _ _ _ _ _ _ _ _ _ _ _ _ hp hi fit a.andE₁ c.andE₁ d₀ e
  exact (observe_row _ _ _ _ _ _ _ _ _ _ a.andE₂.andE₁ hi fit).eqSymm.eqTrans
    (hxy.eqTrans (observe_row _ _ _ _ _ _ _ _ _ _ c.andE₂.andE₁ hi fit))

theorem faithful (U X Y : PTm 3) (v b h d : PTm 2) (p r k z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (ref : Γ ⊢[PRAAx] frame X v h d p (succ (r+r)+k) (r+r) z)
    (a : Γ ⊢[PRAAx] reader U Y v b h d p (succ (r+r)+k) (r+r) r z x)
    (c : Γ ⊢[PRAAx] reader U Y v b h d p (succ (r+r)+k) (r+r) r z y)
    (d₀ : Γ ⊢[PRAAx] equalMod d p (r+r) x y)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] sameMatrix U p (succ (r+r)+k) x y := by
  unfold sameMatrix
  ipra_enter [hi] with [hp,ref,a,c,d₀,e] using [subst_frame,subst_reader,subst_equalMod,subst_record]
  have obs := same_tests _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi a c d₀ e
  have ext := complement _ _ _ _ _ _ _ _ hp hi a.andE₂.andE₂ c.andE₂.andE₂ e
  exact unique_row _ _ _ _ _ _ _ _ _ _ _ hp (le_add_right _ _) ref ext obs

#print axioms faithful

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
