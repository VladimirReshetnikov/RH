import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPivotRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalChart

/-! Explicit reverse membership for a local basis.

Write r for the primitive row and a for the marked pivot. At a
place with split coordinates u,w the tests are a(r·u) = 0 and
w = c a r modulo p². The scalar c is computed by the same two
pivot searches as in the double annihilator argument. This also
covers an order-p or zero mark. The only indices quantified by
the matrix test range over its entries, places and row positions. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLineMembership

open_ipra
open SpreadNeighborBasisChange (Basis negative negative_at)
open SpreadNeighborGenerator (position subst_position)
open SpreadNeighborNormalPivot (pivot subst_pivot)
open SpreadNeighborKernel (dot subst_dot annihilates)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborReflexive (coefficient subst_coefficient)
open SpreadNeighborSplit (dual to_dual from_dual)
open SpreadNeighborIntegral (integral subst_integral column subst_column lattice)
open SpreadNeighborCongruence (accepts subst_accepts)
open SpreadNeighborBasisProducts (split)
open SpreadNeighborPivotRecovery (factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (H : Basis) (w : PTm 2) (p i z y : PTm n) :=
  coefficient (transpose (negative H)) w p i (pairT (position H.mark p i z) z) y

def line (H : Basis) (u w : PTm 2) (p i z y : PTm n) :=
  let a := pivot H.mark p i z
  (rem (a * dot H.row u i z y) (p*p) ≐ zero) ⋏
    multiple H.row w p i z y (scalar H w p i z y * a)

def places (H : Basis) (u w : PTm 2) (p i f x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ line H u w (Syn.shift p) (Syn.shift i)
    (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

def matrix (H : Basis) (u w : PTm 2) (p i f N x y X : PTm n) :=
  integral X N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    places H u w (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift x)
      (column (Syn.shift X) (Syn.shift y) (var 0)))

ipra_subst scalar [subst_coefficient,subst_position]
ipra_subst line [subst_multiple,subst_scalar,subst_pivot,subst_dot]
ipra_subst places [Syn.subst_shift,Syn.shift_subst,subst_line]
ipra_subst matrix [Syn.subst_shift,Syn.shift_subst,subst_integral,subst_column,subst_places]

variable {H : Basis} {u w : PTm 2} {p i f z x y X N c : PTm n}

theorem component (H : Basis) (p i z c t : PTm n) :
    Γ ⊢[PRAAx] c * inst2 (transpose (negative H)) t (pairT (position H.mark p i z) z) ≐
      c * pivot H.mark p i z * inst2 H.row t z := by
  ipra_rw [transpose_at,negative_at]
  unfold pivot
  ipra_ring

theorem to_row (h : Γ ⊢[PRAAx] multiple (transpose (negative H)) w p i
    (pairT (position H.mark p i z) z) y c) :
    Γ ⊢[PRAAx] multiple H.row w p i z y (c*pivot H.mark p i z) := by
  ipra_enter [ht] using [subst_pivot]
  have r := h.allOpen.wk.impE ht
  simp only [Syn.shift,subst_pairT,subst_position] at r
  exact r.eqTrans (congrAp2 remF (component H _ _ _ _ _) (.eqRefl _))

theorem from_row (H : Basis) (c : PTm n)
    (h : Γ ⊢[PRAAx] multiple H.row w p i z y (c*pivot H.mark p i z)) :
    Γ ⊢[PRAAx] multiple (transpose (negative H)) w p i (pairT (position H.mark p i z) z) y c := by
  ipra_enter [ht] using [subst_position]
  have r := h.allOpen.wk.impE ht
  simp only [Syn.shift,PTm.subst_mul,subst_pivot] at r
  exact r.eqTrans (congrAp2 remF (component H _ _ _ _ _).eqSymm (.eqRefl _))

theorem local_test (H : Basis) (u w : PTm 2) (p i z y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let V := transpose (negative H)
    let d := pairT (position H.mark p i z) z
    let L := line H u w p i z y
    let D := dual V w u p i d y y
    Γ ⊢[PRAAx] (L ⟶ D) ⋏ (D ⟶ L) := by
  intro V d L D
  have a := factor (Γ := Γ) H u i z y (position H.mark p i z)
  refine .andI (.impI ?_) (.impI ?_)
  · have h : L :: Γ ⊢[PRAAx] L := Prf.hyp0
    exact to_dual V w u p i d y y (scalar H w p i z y) hp.wk.andE₁
      (.andI (from_row H _ h.andE₂) ((congrAp2 remF a.wk (.eqRefl _)).eqTrans h.andE₁))
  · have h : D :: Γ ⊢[PRAAx] D := Prf.hyp0
    exact .andI ((congrAp2 remF a.wk.eqSymm (.eqRefl _)).eqTrans h.andE₂)
      (to_row (from_dual V w u p i d y y hp.wk h).andE₁)

theorem all_places (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] places H u w p i f x y) :
    Γ ⊢[PRAAx] accepts (split H u w) p i f x y := by
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,SpreadNeighborCongruence.subst_place]
  exact (local_test H u w _ _ _ _ hp).andE₁.impE (h.allOpen.wk.impE hl)

theorem membership (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] matrix H u w p i f N x y X) :
    Γ ⊢[PRAAx] lattice (split H u w) p i f N x y X := by
  refine .andI h.andE₁ ?_
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_accepts,subst_column]
  exact all_places hp (h.andE₂.allOpen.wk.impE ht)

#print axioms local_test
#print axioms membership

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLineMembership
