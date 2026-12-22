import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalSquareBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindow
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Foundations.PowerTactics

/-! # The higher powers in a reciprocal window

At a positive base `p` all widths from the square onward are bounded
by `uₚ = width X Y (p²)`. If the last included power exceeds `Y` it
contributes zero. Otherwise the power itself is at most `Y`. Thus the
product at `p` costs at most `Y^uₚ`. Sum the `uₚ` over *all* positive
bases by the capped inverse square bound. No primality test is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (le_maxT_l le_maxT_r maxT_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem width_mul_le (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (j*width X Y j) (X*Y) :=
  le_trans (Common.mul_le_mul (le_maxT_r X j) (Common.monus_le_self _ X))
    (Division.mul_quo_le (Common.pos_of_one_le (le_trans hx (le_maxT_l X j))))

theorem width_anti (X Y : PTm n) {j k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X) (h : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (width X Y k) (width X Y j) := by
  have d := maxT_le (le_maxT_l X k) (le_trans h (le_maxT_r X k))
  have paid := Division.mul_quo_le (x := X*Y) (Common.pos_of_one_le (le_trans hx (le_maxT_l X k)))
  have q := Division.le_quo_of_mul_le (Common.pos_of_one_le (le_trans hx (le_maxT_l X j)))
    (le_trans (mul_le_mul_right _ d) paid)
  exact Order.monus_le_of_le_add (le_trans q (Common.le_add_monus _ X))

theorem width_zero (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (stop : Γ ⊢[PRAAx] le Y j) : Γ ⊢[PRAAx] width X Y j ≐ zero := by
  have d := le_trans hx (le_maxT_l X j)
  have paid := Division.mul_quo_le (x := X*Y) (Common.pos_of_one_le d)
  exact Common.mul_cancel_le d (le_trans paid
    (le_congr (mul_comm Y X) (.eqRefl _) (mul_le_mul_right X (le_trans stop (le_maxT_r X j)))))

def squareBody : PTm 2 :=
  width (fstT (var 1)) (sndT (var 1)) (succ (var 0)*succ (var 0))

theorem square_at (X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 squareBody i (pairT X Y) ≐ width X Y (succ i*succ i) := by
  ipra_congr_app width [fst_pair X Y,snd_pair X Y,.eqRefl (succ i*succ i)]
    using [inst2,squareBody,subst_width]

/-- Sum the width at `p²` for `p = 1, …, N`. -/
theorem square_sum_le (X Y m N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (rank : Γ ⊢[PRAAx] le X (m*m)) :
    Γ ⊢[PRAAx] le (ap2 (sumF squareBody) N (pairT X Y)) (two*(m*Y)) := by
  refine ReciprocalSquareBound.sum_le squareBody _ N m (X*Y) Y
    (OrderTactics.one_le_of_mul_left (le_trans hx rank)) (mul_le_mul_right Y rank) ?_
  ipra_enter [_hi] with [hx] using [subst_pairT,PTm.subst_mul]
  ipra_scope i sh Δ shifting [X,Y]
  have read := square_at (Γ := Δ) X' Y' i
  exact .andI (le_congr read.eqSymm (.eqRefl _) (width_le X' Y' _ hx))
    (le_congr (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) (width_mul_le X' Y' _ hx))

/-- Index `i` denotes the power with exponent `i+2`. -/
def powerBody : PTm 2 :=
  width (fstT (var 1)) (fstT (sndT (var 1)))
    (pw (sndT (sndT (var 1))) (succ (succ (var 0))))

def higher (X Y p N : PTm n) := ap2 (sumF powerBody) N (pairT X (pairT Y p))

ipra_subst higher

theorem power_at (X Y p i : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody i (pairT X (pairT Y p)) ≐ width X Y (pw p (succ (succ i))) := by
  have read := snd_pair (Γ := Γ) X (pairT Y p)
  ipra_congr (width (var 0) (var 1) (pw (var 2) (succ (succ (var 3)))) : PTm 4)
    with [fst_pair X (pairT Y p),read.fstE,read.sndE,.eqRefl i]
    using [inst2,powerBody,subst_width,pw]

theorem higher_succ (X Y p N : PTm n) :
    Γ ⊢[PRAAx] higher X Y p (succ N) ≐ higher X Y p N+width X Y (pw p (succ (succ N))) :=
  (sum_succ' powerBody N (pairT X (pairT Y p))).eqTrans
    (congrAdd (.eqRefl _) (power_at X Y p N))

private theorem square_le_power (p i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (succ i*succ i) (pw p (succ (succ i))) := by
  have aux : Γ ⊢[PRAAx] le (i*i+num 3*i+num 4) (pw two (succ (succ i))) := by
    ipra_induct i (le_QF _ _) using [pw,subst_ap2]
    · exact le_congr (by ipra_ring) (pw_numeral 2 2).eqSymm (le_refl (num 4))
    · ipra_step [ih] using [pw,subst_ap2]
      ipra_scope j sh Δ
      ipra_le 2*sl ih + 𝔞 (j*succ j) with natEq (pw_succ two (succ (succ j)))
  exact le_trans (by ipra_le 𝔞 i+3) (le_trans aux (pw_le_pw _ hp))

/-- No power beyond the common cutoff changes the total. -/
theorem higher_stable (X Y p N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hp : Γ ⊢[PRAAx] le two p) (fit : Γ ⊢[PRAAx] le Y N) :
    Γ ⊢[PRAAx] higher X Y p N ≐ higher X Y p Y := by
  refine sum_cut_at powerBody (x := pairT X (pairT Y p)) fit ?_
  ipra_enter with [hx,hp] using [subst_pairT,two,one,PTm.subst_succ,PTm.subst_zero]
  ipra_scope i sh Δ shifting [X,Y,p]
  let j := Y'+i
  have top : Δ ⊢[PRAAx] le Y' (succ j*succ j) := by
    ipra_le [j] 𝔞 (j*j)+𝔞 j+𝔞 i+1
  exact (power_at X' Y' p' j).eqTrans
    (width_zero X' Y' _ hx (le_trans top (square_le_power p' j hp)))

/-- The raw sum over exponents `2, …, N+1` at any fixed base `p ≥ 2`. -/
theorem higher_le (X Y p N m : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (rank : Γ ⊢[PRAAx] le X (m*m)) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (higher X Y p N) (two*(m*Y)) := by
  refine ReciprocalSquareBound.sum_le powerBody (pairT X (pairT Y p)) N m (X*Y) Y
    (OrderTactics.one_le_of_mul_left (le_trans hx rank)) (mul_le_mul_right Y rank) ?_
  ipra_enter [_hi] with [hx,hp] using [subst_pairT,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
  ipra_scope i sh Δ shifting [X,Y,p]
  have read := power_at (Γ := Δ) X' Y' p' i
  refine .andI (le_congr read.eqSymm (.eqRefl _) (width_le X' Y' _ hx))
    (le_congr (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) ?_)
  exact le_trans (mul_le_mul_right _ (square_le_power p' i hp)) (width_mul_le X' Y' _ hx)

theorem higher_linear (X Y p N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (higher X Y p N) (N*width X Y (p*p)) := by
  refine sum_le_uniform_bound powerBody (x := pairT X (pairT Y p)) (N := N) (L := width X Y (p*p)) ?_
  ipra_enter [_hi] with [hx,hp] using [subst_pairT,subst_width,PTm.subst_mul]
  ipra_scope i sh Δ shifting [X,Y,p]
  have sq := le_congr (Common.pw_two p') (.eqRefl _) (pw_le_pw_exp hp
    (Order.succ_le_succ (Common.one_le_succ i)))
  exact le_congr (power_at X' Y' p' i).eqSymm (.eqRefl _) (width_anti X' Y' hx sq)

private theorem power_step (X Y p i : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hp : Γ ⊢[PRAAx] le one p)
    (ih : Γ ⊢[PRAAx] le (pw p (higher X Y p i)) (pw Y (width X Y (p*p)))) :
    Γ ⊢[PRAAx] le (pw p (higher X Y p (succ i))) (pw Y (width X Y (p*p))) := by
  ipra_cases (le_total (pw p (succ (succ i))) Y) as [inside,outside] with [hx,hp,ih]
  · have small := le_trans (pw_le_pw_exp hp (le_succ_self (succ i))) inside
    exact le_trans (pw_le_pw_exp hp (higher_linear X Y p (succ i) hx hp))
      (le_congr (pw_pow p (succ i) _) (.eqRefl _) (pw_le_pw _ small))
  · have z := width_zero X Y _ hx outside
    have eq := (higher_succ X Y p i).eqTrans ((congrAdd (.eqRefl _) z).eqTrans (add_zero _))
    exact le_congr (congrAp2 powF eq.eqSymm (.eqRefl _)) (.eqRefl _) ih

/-- Pay for all the powers at one base using only the width at its square. -/
theorem higher_power_le (X Y p N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hy : Γ ⊢[PRAAx] le one Y) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (pw p (higher X Y p N)) (pw Y (width X Y (p*p))) := by
  ipra_induct N (le_QF _ _) using [subst_higher,subst_width,pw]
  · have z := (congrAp2 powF (sum_zero (Γ := Γ) powerBody (pairT X (pairT Y p))) (.eqRefl p)).eqTrans
      (pw_zero p)
    exact le_congr z.eqSymm (.eqRefl _) (pw_one_le hy _)
  · ipra_step [ih] with [hx,hp] using [subst_higher,subst_width,pw]
    exact power_step _ _ _ _ hx hp ih

/-- Any nonnegative exponent below `W` times the total higher width is admissible. -/
theorem weighted_power_le (X Y p N W t : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hy : Γ ⊢[PRAAx] le one Y) (hp : Γ ⊢[PRAAx] le one p)
    (ht : Γ ⊢[PRAAx] le t (W*higher X Y p N)) :
    Γ ⊢[PRAAx] le (pw p t) (pw (pw Y W) (width X Y (p*p))) := by
  refine le_trans (pw_le_pw_exp hp ht) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (pw_le_pw W (higher_power_le X Y p N hx hy hp))

/-- Multiply bounds at bases `1, …, N`. Both the local allowance and
the final bound are powers of `Y`. -/
theorem product_le (f : PTm 2) (z X Y m W N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hy : Γ ⊢[PRAAx] le one Y) (rank : Γ ⊢[PRAAx] le X (m*m))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift z))
        (pw (pw (Syn.shift Y) (Syn.shift W))
          (width (Syn.shift X) (Syn.shift Y) (succ (var 0)*succ (var 0)))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N z) (pw Y (W*(two*(m*Y)))) := by
  have prod := prod_pow_le_bound (Γ := Γ) f one squareBody z z (pairT X Y) (pw Y W) one N (by
    ipra_enter [hi] using [one,pw,subst_ap2,subst_pairT,PTm.subst_succ,PTm.subst_zero]
    ipra_scope i sh Δ shifting [X,Y,W,z]
    have unit : Δ ⊢[PRAAx] pw (inst2 (one : PTm 2) i z') one ≐ one := by
      simpa [inst2] using (pw_one (Γ := Δ) (one : PTm (n+1)))
    have e := congrAp2 powF (square_at (Γ := Δ) X' Y' i) (.eqRefl (pw Y' W'))
    exact le_congr (pw_one _).eqSymm ((congrMul unit e).eqTrans (one_mul _)).eqSymm
      (rows.allOpen.wk.impE hi))
  have paid := le_congr (pw_one _) ((congrMul ((pw_one _).eqTrans (prod_one N z))
    (.eqRefl _)).eqTrans (one_mul _)) prod
  exact le_trans paid (le_congr (.eqRefl _) (pw_pow Y W _)
    (pw_le_pw_exp (pw_one_le hy W) (square_sum_le X Y m N hx rank)))

#print axioms square_sum_le
#print axioms higher_stable
#print axioms higher_le
#print axioms higher_power_le
#print axioms product_le

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
