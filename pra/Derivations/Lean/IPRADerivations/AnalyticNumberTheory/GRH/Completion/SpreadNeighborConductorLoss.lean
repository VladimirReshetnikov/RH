import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFourierDimension

/-! One-sided finite singular series estimate. A conductor q has q^f
channels, with unused or imprimitive channels padded with zero. Losses
are expressed in units 1/H. The elementary inequality
4 q (q−1) ≤ q³ gives a telescoping comparison starting at q=2. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (L : PTm 2) (f q x : PTm n) := ap2 (sumF L) (pw q f) (pairT q x)
def body (L : PTm 2) : PTm 2 := row L (fstT (var 1)) (var 0+two) (sndT (var 1))
def total (L : PTm 2) (f K x : PTm n) := ap2 (sumF (body L)) K (pairT f x)

def pointwise (L : PTm 2) (N Y C H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift C * inst2 L (var 0) (Syn.shift Y)) (Syn.shift H))

def small (L : PTm 2) (f q H x : PTm n) :=
  pointwise L (pw q f) (pairT q x) (pw q (f+num 3)) H

def bounds (L : PTm 2) (f K H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    small L (Syn.shift f) (var 0+two) (Syn.shift H) (Syn.shift x))

ipra_subst row
ipra_subst total
ipra_subst pointwise [Syn.subst_shift,Syn.shift_subst]
ipra_subst small [subst_pointwise]
ipra_subst bounds [subst_small,Syn.subst_shift,Syn.shift_subst]

theorem next (L : PTm 2) (f i x : PTm n) :
    Γ ⊢[PRAAx] total L f (succ i) x ≐ total L f i x + row L f (i+two) x := by
  refine (sum_succ' (body L) i (pairT f x)).eqTrans (congrAdd (.eqRefl _) ?_)
  ipra_eval [body,row]

theorem uniform (L : PTm 2) (N Y C H : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift C * inst2 L (var 0) (Syn.shift Y)) (Syn.shift H))) :
    Γ ⊢[PRAAx] le (C*ap2 (sumF L) N Y) (N*H) := by
  ipra_binduct_upto N
  · ipra_rw [sum_zero]
    ipra_le!
  · ipra_step [ih,hi]
    have localBound := h.allOpen.wk2.impE hi
    unfold Syn.shift at localBound
    ipra_rw [sum_succ']
    exact le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add ih localBound)

theorem row_loss (L : PTm 2) (f q H x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] small L f q H x) :
    Γ ⊢[PRAAx] le (q*q*q*row L f q x) H := by
  apply Common.mul_cancel_le (pw_one_le hq f)
  unfold row
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (uniform L (pw q f) (pairT q x) (pw q (f+num 3)) H h)

theorem step (i H S R : PTm n)
    (h : Γ ⊢[PRAAx] le ((i+two)*(i+two)*(i+two)*R) H)
    (ih : Γ ⊢[PRAAx] le (num 4*(i+one)*S) (i*H)) :
    Γ ⊢[PRAAx] le (num 4*(succ i+one)*(S+R)) (succ i*H) := by
  apply Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one (i+one))
  ipra_le 𝔞 (i+two)*sl ih + sl h + 𝔞 i*𝔞 i*𝔞 (i+two)*𝔞 R

theorem telescope (L : PTm 2) (f K H x : PTm n)
    (h : Γ ⊢[PRAAx] bounds L f K H x) :
    Γ ⊢[PRAAx] le (num 4*(K+one)*total L f K x) (K*H) := by
  ipra_binduct_upto K using [subst_total]
  · unfold total
    ipra_rw [sum_zero]
    ipra_le!
  · ipra_step [ih,hi] using [subst_total]
    have cost := row_loss L _ _ _ _ (by ipra_le!) (h.allOpen.wk2.impE hi)
    ipra_rw [next] using [subst_total]
    exact step _ _ _ _ cost ih

theorem quarter (L : PTm 2) (f K H x : PTm n)
    (h : Γ ⊢[PRAAx] bounds L f K H x) :
    Γ ⊢[PRAAx] le (num 4*total L f K x) H := by
  apply Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one (K+one))
  ipra_le sl (telescope L f K H x h) + 𝔞 H

#print axioms quarter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
