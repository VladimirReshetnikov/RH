import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedMeanDistance

/-! # Translating a finite window

Two cuts of the same prefix reduce the change under a shift of s
to s pairs of endpoint terms. Neither periodicity nor a comparison
between s and the window length M is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianWindow

open_ipra

open GaussianFiniteSumSquaredNorm (divideCount)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalDivisionByNatural (inverse_bound)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qsub_congr)
open MetricTactics (distance_zero_of_bounded)
open QSumTactics (qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {f : PTm 2} {s M x A D H : PTm n}

def window (f : PTm 2) (s M x : PTm n) := sum (offB f) M (pairT s x)
ipra_subst window

private theorem exchange {a b c d : PTm n} (h : Γ ⊢[PRAAx] qadd a b ≐ qadd c d) :
    Γ ⊢[PRAAx] qsub b c ≐ qsub d a := by
  refine Prf.eqTrans ?_ ((qsub_congr h (.eqRefl (qadd a c))).eqTrans ?_)
  · ipra_gauss_eq
  · ipra_gauss_eq

theorem window_difference (f : PTm 2) (s M x : PTm n) :
    Γ ⊢[PRAAx] qsub (window f s M x) (sum f M x) ≐ qsub (window f M s x) (sum f s x) :=
  exchange ((GaussianRationalMatrixFiniteSums.sum_split f s M x).eqSymm.eqTrans
    ((sum_index_congr f (add_comm s M) (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split f M s x)))

def endpointPairs (f : PTm 2) (s M x A D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift s) ⟶
    distanceBounded (inst2 f (Syn.shift M + var 0) (Syn.shift x))
      (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift D))
ipra_subst endpointPairs [Syn.subst_shift,Syn.shift_subst]

theorem window_distance (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] endpointPairs f s M x A D) :
    Γ ⊢[PRAAx] distanceBounded (window f s M x) (sum f M x) (s*A) D := by
  refine bound_congr (window_difference f s M x).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine qsum_distance_bounded (offB f) f s (pairT M x) x A D hd ?_
  ipra_enter [hi]
  exact distance_congr (offset_at f (Syn.shift M) (var 0) (Syn.shift x)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (h.allOpen.wk.impE hi)

def endpointBounds (f : PTm 2) (s M x H D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift s) ⟶
    bounded (inst2 f (Syn.shift M + var 0) (Syn.shift x)) (Syn.shift H) (Syn.shift D) ⋏
    bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift H) (Syn.shift D))
ipra_subst endpointBounds [Syn.subst_shift,Syn.shift_subst]

theorem pairs_of_bounds (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] endpointBounds f s M x H D) :
    Γ ⊢[PRAAx] endpointPairs f s M x (H+H) D := by
  unfold endpointPairs
  ipra_enter [hi] with [hd]
  have p := h.allOpen.wk.impE hi
  exact distance_triangle_same _ _ _ _ _ _ hd (distance_zero_of_bounded hd p.andE₁)
    (distance_symmetric _ _ _ _ hd (distance_zero_of_bounded hd p.andE₂))

theorem window_mean_distance (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] endpointPairs f s M x A D) :
    Γ ⊢[PRAAx] distanceBounded (divideCount M (window f s M x)) (divideCount M (sum f M x))
      (s*A) (M*D) :=
  distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hm hd (inverse_bound M hm) (window_distance hd h))

theorem window_mean_of_bounds (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] endpointBounds f s M x H D) :
    Γ ⊢[PRAAx] distanceBounded (divideCount M (window f s M x)) (divideCount M (sum f M x))
      (s*(H+H)) (M*D) :=
  window_mean_distance hm hd (pairs_of_bounds hd h)

#print axioms window_difference
#print axioms window_distance
#print axioms pairs_of_bounds
#print axioms window_mean_distance
#print axioms window_mean_of_bounds

end LeanProofs.IPRA.Analysis.GaussianWindow
