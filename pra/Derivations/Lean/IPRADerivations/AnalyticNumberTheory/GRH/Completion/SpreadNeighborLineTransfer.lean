import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLineMembership

/-! Local reverse line membership depends only on the two residue
vectors. Transport a scalar witness through the congruences, then
recover the scalar computed from the destination vector. There is
no requirement that the pivot be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLineTransfer

open_ipra
open SpreadNeighborBasisChange (Basis negative)
open SpreadNeighborGenerator (position)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborKernel (dot annihilates body_at)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPlaces (multiple)
open SpreadNeighborLineMembership (line local_test)
open SpreadNeighborSplit (to_dual from_dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def same (u v : PTm 2) (p i x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    rem (inst2 u (var 0) (Syn.shift x)) (Syn.shift p*Syn.shift p) ≐
      rem (inst2 v (var 0) (Syn.shift y)) (Syn.shift p*Syn.shift p))

ipra_subst same [Syn.subst_shift,Syn.shift_subst]

variable {u w U W v : PTm 2} {p i x y z c : PTm n}

theorem reverse (h : Γ ⊢[PRAAx] same u U p i x y) :
    Γ ⊢[PRAAx] same U u p i y x := by
  ipra_enter [ha]
  exact (h.allOpen.wk.impE ha).eqSymm

theorem transport_multiple (h : Γ ⊢[PRAAx] same w W p i x y)
    (r : Γ ⊢[PRAAx] multiple v w p i z x c) :
    Γ ⊢[PRAAx] multiple v W p i z y c := by
  ipra_enter [ha]
  exact (h.allOpen.wk.impE ha).eqSymm.eqTrans (r.allOpen.wk.impE ha)

theorem transport_zero (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] same u U p i x y) (r : Γ ⊢[PRAAx] annihilates v u p i z x) :
    Γ ⊢[PRAAx] annihilates v U p i z y := by
  refine .eqTrans ?_ r
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le (two_square hp)) ?_
  ipra_enter [ha] with [hp]
  ipra_rw [body_at,body_at]
  exact rem_mul_congr (Common.pos_of_two_le (two_square hp)) (.eqRefl _)
    (h.allOpen.wk.impE ha).eqSymm

theorem transport (H : Basis) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] same u U p i x y) (b : Γ ⊢[PRAAx] same w W p i x y)
    (h : Γ ⊢[PRAAx] line H u w p i z x) :
    Γ ⊢[PRAAx] line H U W p i z y := by
  let V := transpose (negative H)
  let t := pairT (position H.mark p i z) z
  have m := from_dual V w u p i t x x hp ((local_test H u w p i z x hp).andE₁.impE h)
  exact (local_test H U W p i z y hp).andE₂.impE
    (to_dual V W U p i t y y _ hp.andE₁
      (.andI (transport_multiple b m.andE₁) (transport_zero hp.andE₁ a m.andE₂)))

theorem equivalent (H : Basis) (z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] same u U p i x y) (b : Γ ⊢[PRAAx] same w W p i x y) :
    let L := line H u w p i z x
    let R := line H U W p i z y
    Γ ⊢[PRAAx] (L ⟶ R) ⋏ (R ⟶ L) := by
  intro L R
  exact .andI (.impI (transport H hp.wk a.wk b.wk Prf.hyp0))
    (.impI (transport H hp.wk (reverse a).wk (reverse b).wk Prf.hyp0))

#print axioms equivalent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLineTransfer
