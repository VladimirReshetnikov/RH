import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdPhiSum
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.LogicTactics

/-! # One gcd coordinate in a weighted divisor sum

For each d count all multiples of d in [0,N), including zero.
This count works even when d does not divide N. Summing over one
new gcd coordinate multiplies each divisor term by exactly that count. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (mulBody inst2_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdPhiSum (div_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiples (N d : PTm n) := ap2 (sumF mulBody) N d
ipra_subst multiples

def term (f : PTm 2) (k : ℕ) (N g d : PTm n) :=
  (sg d * eqb (rem g d) zero) * inst2 f d N * pw (multiples N d) (num k)
ipra_subst term [sg,subst_inst2,subst_multiples]

def divisorBody (f : PTm 2) (k : ℕ) : PTm 2 :=
  term f k (sndT (var 1)) (fstT (var 1)) (var 0)

def weighted (f : PTm 2) (k : ℕ) (N g : PTm n) :=
  ap2 (sumF (divisorBody f k)) (succ N) (pairT g N)
ipra_subst weighted

theorem divisor_at (f : PTm 2) (k : ℕ) (N g d : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody f k) d (pairT g N) ≐ term f k N g d := by
  ipra_eval [divisorBody,subst_term]

private theorem mask_gcd (v g d : PTm n) :
    Γ ⊢[PRAAx] sg d * eqb (rem (gcd v g) d) zero ≐
      (sg d * eqb (rem g d) zero) * eqb (rem v d) zero := by
  ipra_rcases zero_or_succ d as hz | hp
  · have h := (Common.congrSg hz).eqTrans sg_zero
    exact (mul_eq_zero_of_left h).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left h)).eqSymm
  · exact (congrMul (.eqRefl _) (div_gcd (d := v) (e := g) hp)).eqTrans (by ipra_ring)

theorem term_gcd (f : PTm 2) (k : ℕ) (N g d v : PTm n) :
    Γ ⊢[PRAAx] term f k N (gcd v g) d ≐ term f k N g d * inst2 mulBody v d := by
  rw [inst2_mul]
  unfold term
  exact (congrMul (congrMul (mask_gcd v g d) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)

theorem term_succ (f : PTm 2) (k : ℕ) (N g d : PTm n) :
    Γ ⊢[PRAAx] term f (k+1) N g d ≐ term f k N g d * multiples N d :=
  (congrMul (.eqRefl _) (pw_succ _ (num k))).eqTrans (mul_assoc _ _ _).eqSymm

def rectangle (f : PTm 2) (k : ℕ) : PTm 3 :=
  term f k (sndT (var 2)) (gcd (var 0) (fstT (var 2))) (var 1)

private theorem rectangle_at (f : PTm 2) (k : ℕ) (N g v d : PTm n) :
    Γ ⊢[PRAAx] inst3 (rectangle f k) v d (pairT g N) ≐ term f k N (gcd v g) d := by
  ipra_eval [rectangle,subst_term,Gcd.subst_gcd]

theorem row_sum (f : PTm 2) (k : ℕ) (N g v : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (rectangle f k)) v (pairT (succ N) (pairT g N)) ≐
      weighted f k N (gcd v g) := by
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hd] using [↓Gcd.subst_gcd]
  exact (Fubini.row_pt _ _ _ _).eqTrans
    ((rectangle_at f k _ _ _ _).eqTrans (divisor_at f k _ _ _).eqSymm)

private theorem column_sum (f : PTm 2) (k : ℕ) (N g d : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (rectangle f k)) d (pairT N (pairT g N)) ≐
      inst2 (divisorBody f (k+1)) d (pairT g N) := by
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((divisor_at f (k+1) N g d).eqTrans (term_succ f k N g d)).eqSymm)
  refine sum_scale_bounded _ mulBody N (term f k N g d) d _ ?_
  ipra_enter [_hv] using [subst_term]
  exact (Fubini.col_pt _ _ _ _).eqTrans
    ((rectangle_at f k _ _ _ _).eqTrans (term_gcd f k _ _ _ _))

/-- Sum the same rectangle first over divisors, then over the new coordinate. -/
theorem weighted_step (f : PTm 2) (k : ℕ) (N g : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (rectangle f k))) N (pairT (succ N) (pairT g N)) ≐
      weighted f (k+1) N g := by
  refine (fubini (rectangle f k) N (succ N) (pairT g N)).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hd]
  exact column_sum _ _ _ _ _

#print axioms divisor_at
#print axioms term_gcd
#print axioms term_succ
#print axioms row_sum
#print axioms weighted_step

end LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient
