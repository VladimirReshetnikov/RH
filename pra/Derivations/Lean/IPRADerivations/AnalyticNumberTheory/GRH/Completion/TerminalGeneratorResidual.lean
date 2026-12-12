import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorCoefficients
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! The error vector is Vc − v. Its actual Vᵀ row dots are small
because VᵀV is close to the rounded Hankel matrix and the recovered
coefficients c have already been bounded. No symmetry or reality of
the sampled generator images is used. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCharacteristicFactorBounds (entryDistances entry_distance_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at product_lookup)
open GaussianRationalMetric (distanceBounded bounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (finite_sum_difference difference_body_at)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalRowElimination (rowDot dot_body_at dotBody dotData)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianScalarCramerBound (cost)
open TerminalGeneratorCoefficients
  (dualMatrix column small values values_at dot expected observed fits cap estimate coefficients)
open TerminalGeneratorHankel (images close distances product rounded)
open TerminalGeneratorInverse (dual dual_entries)
open TerminalGeneratorRank (inverseBound denominator)
open TerminalIndexedMatrix (mul get assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prediction (A P m : PTm n) := mul (W A m) (column P m) m
def diffBody : PTm 2 := qsub (cell (fstT (var 1)) (var 0) zero) (entry (sndT (var 1)) (var 0))
def errors (X V m : PTm n) := sequence diffBody m (pairT X V)
def tolerance (m C : PTm n) := m*C+one
def loss (m H Q B : PTm n) :=
  let E := tolerance m (cap m H Q B)
  cost m (pw H m + E) E (inverseBound m Q)

ipra_subst prediction
ipra_subst errors
ipra_subst tolerance
ipra_subst loss

theorem error_at (X V m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (errors X V m) i ≐ qsub (cell X i zero) (entry V i) := by
  refine (sequence_decode diffBody (x := pairT X V) hi).eqTrans ?_
  ipra_eval [diffBody]

theorem subtract (A X V m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rowDot A m (errors X V m) i ≐
      qsub (cell (mul A X m) i zero) (rowDot A m V i) := by
  refine Prf.eqTrans ?_ (qsub_congr (dot A X m i hi) (.eqRefl _))
  refine Prf.eqTrans ?_ (finite_sum_difference dotBody dotBody m
    (dotData A (values X m) i) (dotData A V i))
  unfold rowDot
  ipra_qsum_congr [hj]
  ipra_scope j sh Δ shifting [A,X,V,m,i]
  have r := (dot_body_at A' (values X' m') i' j).eqTrans (qmul_congr (.eqRefl _) (values_at _ _ _ hj))
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (error_at _ _ _ _ hj)).eqTrans
    ((multiplication_difference _ _ _).eqSymm.eqTrans
      ((qsub_congr r (dot_body_at A' V' i' j)).eqSymm.eqTrans (difference_body_at _ _ _ _ _).eqSymm)))

private theorem term (x y c C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] distanceBounded x y one D) (h : Γ ⊢[PRAAx] bounded c C one) :
    Γ ⊢[PRAAx] distanceBounded (qmul x c) (qmul y c) C D := by
  have t := (qsub_congr (Γ := Γ) (qmul_commutative x c) (qmul_commutative y c)).eqTrans
    ((multiplication_difference c x y).eqTrans (qmul_commutative _ _))
  exact bound_congr t.eqSymm (one_mul C) (.eqRefl _) (bounded_product_one_right hD e h)

theorem perturb (A P m C D i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] small P m C) (e : Γ ⊢[PRAAx] entryDistances (product A m) (rounded A m) m one D) :
    Γ ⊢[PRAAx] distanceBounded (cell (mul (dualMatrix A m) (prediction A P m) m) i zero)
      (observed A P m i) (m*C) D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have l := (get (assoc (dualMatrix A m) (W A m) (column P m) m) hi hm).eqSymm.eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hm)
  have r := right_map_cell (rounded A m) (column P m) m m m i zero hi hm
  refine distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_dist C D [hj] with [hD,h,e,hi]
  ipra_scope j sh Δ shifting [A,m,i]
  ipra_specialize h at j as b with [hj] using [small]
  have x := (right_map_cell (dualMatrix A' m') (W A' m') m' m' m' i' j hi hj).eqTrans
    (product_lookup _ _ _ _ _ hi hj).eqSymm
  have d := entry_distance_at _ _ _ _ _ _ _ e hi hj
  exact distance_congr ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr x (.eqRefl _))).eqSymm
    (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (term _ _ _ _ _ hD d b)

theorem transformed (A P V m C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] small P m C) (e : Γ ⊢[PRAAx] entryDistances (product A m) (rounded A m) m one D)
    (f : Γ ⊢[PRAAx] fits A P V m D) :
    Γ ⊢[PRAAx] GaussianScalarCramerBound.residual (dualMatrix A m)
      (errors (prediction A P m) V m) m (tolerance m C) D := by
  unfold GaussianScalarCramerBound.residual
  ipra_enter [hi] with [hD,h,e,f]
  ipra_scope i sh Δ shifting [A,P,V,m]
  ipra_specialize f at i as t with [hi] using [fits]
  exact bound_congr (subtract (dualMatrix A' m') (prediction A' P' m') V' m' i hi).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ hD (perturb _ _ _ _ _ _ hi hD h e) t)

theorem at_image (A P V m H Q B D i : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D) (ok : Γ ⊢[PRAAx] close A m D)
    (hv : Γ ⊢[PRAAx] images V m B) (f : Γ ⊢[PRAAx] fits A P V m D)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      distanceBounded (cell (prediction A P m) i zero) (entry V i) (loss m H Q B) D := by
  have hD := le_trans (Common.one_le_succ _) pay
  have b := coefficients A P V m H Q B D ha hH hQ h sep pay ok hv f
  have t := transformed _ _ _ _ _ _ hD b (distances _ _ _ ha ok) f
  exact bound_congr (error_at _ _ _ _ hi) (.eqRefl _) (.eqRefl _)
    (estimate _ _ _ _ _ _ _ _ hi (dual_entries _ _ _ ha hH h) hD t (dual _ _ _ ha hQ sep))

#print axioms transformed
#print axioms at_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorResidual
