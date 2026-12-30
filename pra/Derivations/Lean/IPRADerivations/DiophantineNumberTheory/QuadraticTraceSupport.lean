import IPRADerivations.DiophantineNumberTheory.QuadraticTraceColumns
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDual
import IPRADerivations.Foundations.SignedRowDivisibility
import IPRADerivations.Core.OrderTactics

/-! # Recovering the integral coefficients of a supported column

Test A − (2r−1)B modulo 2P and RB modulo P. The first test
reconstructs A from the integral pair (a,B) and the second gives
exact division of the matrix image. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra

open LeanProofs.IPRA.ZB (testDiv subst_testDiv divides_at action actionArgs subst_actionArgs)
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left one_le_of_mul_right)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open SignedEuclidean (euclidean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def check (R A B : ZB) (N P r x : PTm n) :=
  testDiv (delta A B) N (data N P r x) (two*P) *
  testDiv (action R (lift B)) N (actionArgs N P (data N P r x)) P

ipra_subst check [subst_testDiv,subst_data,subst_actionArgs,two]

theorem recover (R A B : ZB) (N P r x i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (A.val i x) (ZT.ofNat two * (a A B).val i (data N P r x) + B.val i x) := by
  have e := divides_at (delta A B) N (data N P r x) (two*P) i (one_le_of_mul_left h) hi
  have d := euclidean ((delta A B).val i (data N P r x)) (two*P) (Common.one_le_two_mul _ hp)
  ipra_lc -ZT.toZ_eq (delta_at A B N P r x i) + ZT.toZ_eq d.andE₁ + natEq e -
    𝔞 (two*P) * ZT.toZ_eq (u_at A B N P r x i) - 2 * ZT.toZ_eq (a_at A B N P r x i) -
    2 * (𝔞 r - 1) * ZT.toZ_eq (lift_at B N P r x i)

theorem split_data (A B : ZB) (N P r x : PTm n) :
    Γ ⊢[PRAAx] split (a A B) (lift B) (u A B) N P r (data N P r x) := by
  unfold split ZB.combination
  ipra_enter [_hi] using [subst_data,ZT.subst_sub,ZT.subst_ofNat]
  exact a_at A B _ _ _ _ _

private theorem quotient_exact {b c : ZT n} {P : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] SignedEuclidean.remainder b P ≐ zero)
    (d : Γ ⊢[PRAAx] ZT.eq c (SignedEuclidean.quotient b P)) :
    Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat P * c) := by
  ipra_lc ZT.toZ_eq (euclidean b P hp).andE₁ + natEq e - 𝔞 P * ZT.toZ_eq d

theorem dual_right (R A B : ZB) (N P r x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) :
    Γ ⊢[PRAAx] dual R (lift B) (v R B) N P P (data N P r x) := by
  unfold dual ZB.multiple
  ipra_enter [hi] with [h,hp] using [subst_check,subst_data,subst_actionArgs,ZT.subst_ofNat]
  ipra_scope i sh Δ shifting [N,P,r,x]
  let q := actionArgs N' P' (data N' P' r' x')
  have e := divides_at (action R (lift B)) N' q P' i (one_le_of_mul_right h) hi
  exact quotient_exact hp e (v_at R B N' P' r' x' i)

theorem dual_left (R A B : ZB) (N P r x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) :
    Γ ⊢[PRAAx] dual R (a A B) (z R A B) N P P (data N P r x) := by
  refine dual_of_split R _ _ _ _ _ _ _ _ _ _ (split_data A B N P r x)
    (dual_right R A B N P r x hp h) ?_
  unfold ZB.combination
  ipra_enter [_hi] using [subst_data,subst_actionArgs,ZT.subst_sub,ZT.subst_ofNat]
  exact z_at R A B _ _ _ _ _

theorem digit_at (R A B : ZB) (N P t k m x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (pos : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] dvd P (pw t k)) (hm : Γ ⊢[PRAAx] dvd m t)
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N P)
    (hx : Γ ⊢[PRAAx] le one (check R A B N P (root t k) x))
    (hy : Γ ⊢[PRAAx] le one (check R A B N P (root t k) y)) :
    let r := root t k
    let i := data N P r x
    let j := data N P r y
    Γ ⊢[PRAAx] readDigit R (a A B) (lift B) N P P t m i j ≐
      rem (ZB.digitDot (z R A B) (u A B) N i j m) m :=
  digit R _ _ _ _ _ N P P t k m _ _ hp pos h hm hs (split_data _ _ _ _ _ _)
    (split_data _ _ _ _ _ _) (dual_left R A B _ _ _ _ hp hx) (dual_right R A B _ _ _ _ hp hy)

#print axioms recover
#print axioms split_data
#print axioms dual_right
#print axioms dual_left
#print axioms digit_at

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
