import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinActivePrimitive
import IPRADerivations.Core.BinderTactics

/-! Sum the finite column errors with their original nonnegative
arithmetic masses and a common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinWeightedFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalHorner (qzero)
open GaussianRationalPowerDifference (distance_refl_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedTerms (f g w : PTm 2) (N x y t C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
      (inst2 w (var 0) (Syn.shift t)*Syn.shift C) (Syn.shift D))
ipra_subst weightedTerms [Syn.shift_subst,Syn.subst_shift]

private theorem weighted_term_at (f g w : PTm 2) (N x y t C D i : PTm n)
    (h : Γ ⊢[PRAAx] weightedTerms f g w N x y t C D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) (inst2 w i t*C) D := by
  ipra_elim h at i with [hi] using [weightedTerms]

/-- Preserve the sum of the literal nonnegative row weights in the
aggregate error rather than replacing each by an external bound. -/
theorem weighted_sum_distance (f g w : PTm 2) (N x y t C D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] weightedTerms f g w N x y t C D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (ap2 (sumF w) N t*C) D := by
  let P : Fm PTm (n+1) :=
    distanceBounded (sum f (var 0) (Syn.shift x)) (sum g (var 0) (Syn.shift y))
      (ap2 (sumF w) (var 0) (Syn.shift t)*Syn.shift C) (Syn.shift D)
  ipra_qfind_upto N with P (le_QF _ _) [P,subst_sum,subst_distanceBounded]
  · exact distance_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm
      (GaussianRationalFiniteSum.sum_zero g y).eqSymm
      (((congrMul (LeanProofs.IPRA.sum_zero w t) (.eqRefl C)).eqTrans (zero_mul C)).eqSymm)
      (.eqRefl _) (distance_refl_zero qzero D hd)
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Y := Syn.shift y
    let T := Syn.shift t
    let A := Syn.shift C
    let B := Syn.shift D
    let Δ := lt i (Syn.shift N) :: P :: Γ.map Fm.shift
    have hh : Δ ⊢[PRAAx] weightedTerms f g w (Syn.shift N) X Y T A B := by
      simpa only [Δ,X,Y,T,A,B,Fm.shift,Syn.shift,subst_weightedTerms] using h.shift.wk2
    have hB : Δ ⊢[PRAAx] le one B := (Order.shift_one_le hd).wk2
    have ih : Δ ⊢[PRAAx] distanceBounded (sum f i X) (sum g i Y) (ap2 (sumF w) i T*A) B := Prf.hyp1
    have cur := weighted_term_at f g w (Syn.shift N) X Y T A B i hh Prf.hyp0
    have added := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hB ih cur
    have pay : Δ ⊢[PRAAx] ap2 (sumF w) i T*A+inst2 w i T*A ≐ ap2 (sumF w) (succ i) T*A :=
      (by ipra_ring : Δ ⊢[PRAAx] ap2 (sumF w) i T*A+inst2 w i T*A ≐
        (ap2 (sumF w) i T+inst2 w i T)*A).eqTrans
        (congrMul (LeanProofs.IPRA.sum_succ w i T).eqSymm (.eqRefl _))
    exact distance_congr (GaussianRationalFiniteSum.sum_succ f i X).eqSymm
      (GaussianRationalFiniteSum.sum_succ g i Y).eqSymm pay (.eqRefl _) added

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinWeightedFold
