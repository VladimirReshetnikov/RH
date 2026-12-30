import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedTotal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianApproximateComparison
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Errors in a weighted average of finite sums

The total error is bounded by the sum of the weight bounds
times the common error of the inner sums. The two sums may
use different input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (timesCount subst_timesCount)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_multiply multiply_body_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open QSumTactics (qsum_compile_sub qsum_read_sub)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f h g a : PTm 2} {N M x y z Q D E : PTm n}

theorem weighted_distance (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 h (var 0) (Syn.shift y))
        (inst2 g (var 0) (Syn.shift z) * Syn.shift E) (Syn.shift D))) :
    Γ ⊢[PRAAx] distanceBounded (sum f M x) (sum h M y) (ap2 (sumF g) M z * E) D := by
  refine bound_congr (qsum_compile_sub f h M x y (.eqRefl _) (.eqRefl _)).eqSymm
    (.eqRefl _) (.eqRefl _) (weighted_total hd ?_)
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_bounded,PTm.subst_mul]
  exact bound_congr (qsum_read_sub f h _ _ _ (.eqRefl _) (.eqRefl _)).eqSymm
    (.eqRefl _) (.eqRefl _) (cap.allOpen.wk.impE hi)

def weightedErrors (f h a g : PTm 2) (N M x E Q D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let v := fun t => inst2 t (var 0) (Syn.shift x)
    bounded (v a) (v g) (Syn.shift D) ⋏
    distanceBounded (timesCount (Syn.shift N) (v f)) (v h) (Syn.shift E) (Syn.shift Q))

ipra_subst weightedErrors [Syn.subst_shift,Syn.shift_subst,subst_bounded,subst_distanceBounded,
  subst_inst2,subst_timesCount]

private theorem swap_scale (a u N : PTm n) :
    Γ ⊢[PRAAx] qmul a (timesCount N u) ≐ timesCount N (qmul u a) := by
  unfold timesCount
  ipra_gauss_eq

theorem weighted_errors (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightedErrors f h a g N M x E Q D) :
    Γ ⊢[PRAAx] distanceBounded (timesCount N (sum (qmul f a) M x))
      (sum (qmul h a) M x) (ap2 (sumF g) M x * E) (D*Q) := by
  refine distance_congr (sum_multiply (qmul f a) (pairT (natCode N) scalarZero) M x)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (weighted_distance (Common.one_le_mul _ _ hd hq) ?_)
  ipra_enter [hi] with [hd,hq] using [subst_distanceBounded,subst_inst2,subst_pairT,
    subst_natCode,subst_scalarZero,PTm.subst_mul]
  have row := cap.allOpen.wk.impE hi
  have e := distance_mul_left hd hq row.andE₁ row.andE₂
  refine distance_congr ?_ ?_ (.eqRefl _) (.eqRefl _) e
  · refine (swap_scale _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (multiply_body_at (qmul f a) _ _ _).eqSymm
    simp only [timesCount,inst2,subst_qmul]
    exact .eqRefl _
  · simp only [inst2,subst_qmul]
    exact GaussianRationalPowerAlgebra.qmul_commutative _ _

#print axioms weighted_distance
#print axioms weighted_errors

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
