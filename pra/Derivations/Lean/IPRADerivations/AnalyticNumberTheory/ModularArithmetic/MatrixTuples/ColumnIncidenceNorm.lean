import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIncidence
import IPRADerivations.Combinatorics.FrameMoments.Norm

/-! # A square norm from independent prefixes and fixed bases

In dimension d r, a j-frame occupies d j ordinary columns. It
suffices to count such prefixes on the support and to sum the
weights against the test at each fixed basis. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (columnWeights subst_columnWeights profile alternatingProduct vanishing subst_total
    moment_vanish moment_top norm_of_moments)
open LeanProofs.IPRA.Foundations.SignedGram (square)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d r j M x : PTm n}
variable {f : ZB} {t g : PTm 2}

/-- The test g reads a packed prefix and the parameters (row, (j, x)).
Its weighted sum over rows has value K for every basis. -/
def frameTests (f : ZB) (t g : PTm 2) (p d r j M x : PTm n) (K : ZT n) :=
  prefixCounts f t g p (d*r) (d*j) (pw p d) j M x (pairT j x) ⋏
    columnWeights f (incident g) M (survivors p (d*r) one) x
      (testData p (d*r) (d*j) (pairT j x)) K

def belowTests (f : ZB) (t g : PTm 2) (p d r M x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ le one (var 0) ⟶
    frameTests f t g (Syn.shift p) (Syn.shift d) (Syn.shift r) (var 0) (Syn.shift M) (Syn.shift x)
      (ZT.ofNat zero))

ipra_subst frameTests [subst_prefixCounts,subst_columnWeights,subst_survivors,subst_testData]
ipra_subst belowTests [Syn.shift_subst,Syn.subst_shift,subst_frameTests,ZT.subst_ofNat]

theorem belowTests_at (h : Γ ⊢[PRAAx] belowTests f t g p d r M x)
    (hj : Γ ⊢[PRAAx] lt j r) (hj1 : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] frameTests f t g p d r j M x (ZT.ofNat zero) := by
  unfold belowTests at h
  ipra_elim h at j with [hj,hj1] using [subst_frameTests,ZT.subst_ofNat]

theorem vanishing_of_bases (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r) (h : Γ ⊢[PRAAx] belowTests f t g p d r M x) :
    Γ ⊢[PRAAx] vanishing f t (pw p d) r M x := by
  unfold vanishing
  ipra_enter [hj,hj1] with [hp,hd,hr,h] using [Fermat.subst_prime,subst_belowTests,subst_total]
  have a := belowTests_at h hj hj1
  have hi := mul_le_mul_left (Syn.shift d) (le_of_lt hj)
  exact moment_vanish _ (completion_positive hp.andE₁ hi)
    (incidence_counts hp (Common.one_le_mul _ _ hd hr) hi a.andE₁) a.andE₂

/-- The natural multiplier p^(d r) − 1 clears the denominator of
the signed square norm. The number of rows may include zero weights. -/
theorem norm_of_bases (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] profile f t (pw p d) r M x)
    (hz : Γ ⊢[PRAAx] belowTests f t g p d r M x)
    (ht : Γ ⊢[PRAAx] frameTests f t g p d r r M x (alternatingProduct (pw p d) (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p (d*r)) one) * (square f).sum M x)
      (ZT.ofNat (r * survivors p (d*r) one)) := by
  have hn := Common.one_le_mul _ _ hd hr
  have hq := le_trans hp.andE₁ (le_base_pw hd)
  have top := moment_top (completion_full _ _) (incidence_counts hp hn (le_refl _) ht.andE₁) ht.andE₂
  have e := norm_of_moments hq hr hs (vanishing_of_bases hp hd hr hz) top
  ipra_rw [pw_pow] at e using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  exact e

#print axioms norm_of_bases

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
