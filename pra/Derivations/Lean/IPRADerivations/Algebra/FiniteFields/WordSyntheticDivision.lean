import IPRADerivations.Algebra.FiniteFields.WordSyntheticQuotient
import IPRADerivations.Core.LogicTactics

/-! # Removing one root from a field polynomial

For a prefix f of the input, the quotient prefix g satisfies
g(y) y + f(x) = g(y) x + f(y). The two-sided equality keeps
subtraction out of the induction. If both x and y are roots and
x ≠ y, cancellation forces g(y) = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Algebra.FiniteFields.RootBound

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x y r u L k t a b : PTm n}

private theorem expand (h : Γ ⊢[PRAAx] valid p d H) (a b x : PTm n) :
    Γ ⊢[PRAAx] mul p d H (plus p d a b) x ≐ plus p d (mul p d H a x) (mul p d H b x) :=
  (comm h _ _).eqTrans ((distribute h _ _ _).eqTrans
    (congr_plus p d (comm h _ _) (comm h _ _)))

private theorem advance_balance (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (ht : Γ ⊢[PRAAx] lt t (pw p d)) (c : PTm n)
    (eq : Γ ⊢[PRAAx] plus p d (mul p d H t y) a ≐ plus p d (mul p d H t x) b) :
    let v := plus p d (mul p d H t y) a
    Γ ⊢[PRAAx] plus p d (mul p d H v y) (plus p d (mul p d H a x) c) ≐
      plus p d (mul p d H v x) (plus p d (mul p d H b y) c) := by
  intro v
  have same := (assoc h ht hx hy).eqTrans
    ((mul_congr_right p d H t (comm h x y)).eqTrans (assoc h ht hy hx).eqSymm)
  have left : Γ ⊢[PRAAx] mul p d H v y ≐
      plus p d (mul p d H (mul p d H t y) x) (mul p d H b y) := by
    unfold v
    ipra_rw [eq,expand h _ _ y,same] using [subst_mul,subst_plus]
  refine (congr_plus _ _ left (.eqRefl _)).eqTrans ?_
  exact (exchange h _ _ _ _).eqTrans
    (congr_plus _ _ (expand h _ _ x).eqSymm (.eqRefl _))

private theorem quotient_step (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d)) (x y u : PTm n) (hk : Γ ⊢[PRAAx] lt k L) :
    let v := quotient p d H x r u L
    Γ ⊢[PRAAx] scan p d H y (pw p d) v L (succ k) ≐
      plus p d (mul p d H (scan p d H y (pw p d) v L k) y) (scan p d H x r u (succ L) (succ k)) := by
  intro v
  refine (scan_next p d H y _ v L k).eqTrans (congr_plus _ _ (.eqRefl _) ?_)
  refine (quotient_at h hr small x u (Common.monus_succ_lt L k hk)).eqTrans ?_
  ipra_rw [Common.monus_monus_of_le hk] using [subst_scan]

theorem balance (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (u : PTm n) (hk : Γ ⊢[PRAAx] le k L) :
    let t := scan p d H y (pw p d) (quotient p d H x r u L) L k
    Γ ⊢[PRAAx] plus p d (mul p d H t y) (scan p d H x r u (succ L) (succ k)) ≐
      plus p d (mul p d H t x) (scan p d H y r u (succ L) (succ k)) := by
  dsimp only
  ipra_induct_upto k using [subst_plus,subst_mul,subst_scan,subst_quotient,pw]
  · ipra_rw [start,scan_next p d H x r u _ zero,scan_next p d H y r u _ zero,
      start p d H x r u _,start p d H y r u _,comm h zero y,comm h zero x,
      right_zero h y,right_zero h x] using [subst_plus,subst_mul]
  · ipra_step [ih,hi] with [h,hr,small,hx,hy,hk] using
      [subst_valid,subst_plus,subst_mul,subst_scan,subst_quotient,pw]
    ipra_scope i sh Δ shifting [p,d,H,x,y,r,u,L]
    have hiL := lt_of_lt_of_le hi hk
    have step := quotient_step h hr small x' y' u' hiL
    have factor (z : PTm (n+1)) :=
      (comm h _ z).eqTrans ((mul_congr_right p' d' H' z step).eqTrans (comm h z _))
    refine (congr_plus p' d' (factor y') (scan_next p' d' H' x' r' u' (succ L') (succ i))).eqTrans
      (Prf.eqTrans ?_ (congr_plus p' d' (factor x')
        (scan_next p' d' H' y' r' u' (succ L') (succ i))).eqSymm)
    exact advance_balance h hx hy
      (scan_lt h (pw_one_le (pos h) d') (le_refl _) _ _ _ _) _ ih

theorem quotient_root (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (ne : Γ ⊢[PRAAx] neg (y ≐ x))
    (fx : Γ ⊢[PRAAx] scan p d H x r u (succ L) (succ L) ≐ zero)
    (fy : Γ ⊢[PRAAx] scan p d H y r u (succ L) (succ L) ≐ zero) :
    Γ ⊢[PRAAx] scan p d H y (pw p d) (quotient p d H x r u L) L L ≐ zero := by
  let v := quotient p d H x r u L
  have eq := balance h hr small hx hy u (le_refl L)
  dsimp only at eq
  ipra_rw [fx,fy] at eq using [subst_plus]
  have e := cancel_plus h (bound h _ _) (bound h _ _) eq
  have fit := scan_lt h (pw_one_le (pos h) d) (le_refl _) y v L L
  ipra_by_contra nz
  exact ne.wk.impE (WordField.cancel h.wk (.andI fit.wk nz) hy.wk hx.wk e.wk)

#print axioms balance
#print axioms quotient_root

end LeanProofs.IPRA.Algebra.FiniteFields.RootBound
