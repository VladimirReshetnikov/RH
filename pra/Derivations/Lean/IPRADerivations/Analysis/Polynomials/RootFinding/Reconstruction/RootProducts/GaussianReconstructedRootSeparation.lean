import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructedRootCofactorBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalSeparatedDeflation

/-! # A derivative floor separates the actual reconstructed roots -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReconstructedRootSeparation

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDeflation (remaining)
open GaussianRationalFiniteProduct (qprod product_index_congr product_split product_zero offset_at)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation lower_to_cleared)
open GaussianRationalMetric (bounded qsub bounded_to_cleared)
open GaussianRationalReciprocal (bound_congr bounded_difference_one bounded_product_one)
open GaussianRationalReconstruction (suffix reconstruct)
open GaussianRationalStability (pointsBounded point_bound_at subst_pointsBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianVandermondeNewtonPolynomials
  (differenceBody differenceData differenceProduct difference_body_at difference_succ subst_differenceData)
open GaussianReconstructedRootCofactorBound (suffix_value_bound)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

/-- A positive product floor and a bound on one factor give a floor on the other factor. -/
theorem lower_of_bounded_cofactor (a b H Q : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hQ : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] lower (qmul a b) one H) (hb : Γ ⊢[PRAAx] bounded b Q one) :
    Γ ⊢[PRAAx] lower a one (H*Q) := by
  let da := rawDen a
  let db := rawDen b
  let na := ComplexLogarithmRemainder.normSq (rawGaussian a)
  let nb := ComplexLogarithmRemainder.normSq (rawGaussian b)
  have ad := raw_den_positive (Γ := Γ) a
  have bd := raw_den_positive (Γ := Γ) b
  have both := positive_product _ _ ad bd
  have pos := positive_product _ _ hH hQ
  have raw := lower_to_cleared (qmul a b) (ComplexLogarithmRemainder.mul (rawGaussian a) (rawGaussian b)) (da*db)
    one H both hH (GaussianRationalHorner.qmul_represents _ _ _ _ _ _ ad bd (raw_represents a) (raw_represents b)) hr
  have norm := ComplexLogarithmRemainder.normSq_mul (Γ := Γ) (rawGaussian a) (rawGaussian b)
  have before : Γ ⊢[PRAAx] le ((da*db)*(da*db)) (H*H*(na*nb)) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl _) norm) raw
  have limit : Γ ⊢[PRAAx] le nb (Q*Q*(db*db)) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (bounded_to_cleared b (rawGaussian b) db Q one bd (le_refl one) (raw_represents b) hb)
  have after : Γ ⊢[PRAAx] le ((da*db)*(da*db)) ((H*H*na)*(Q*Q*(db*db))) :=
    le_trans before (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (H*H*na) limit))
  apply lower_from_representation a (rawGaussian a) da one (H*Q) ad pos (raw_represents a)
  exact RationalValueBounds.positive_cancel (positive_product _ _ bd bd)
    (le_congr (by ipra_ring) (by ipra_ring) after)

private theorem difference_window_bound (L z R p k : PTm n)
    (points : Γ ⊢[PRAAx] pointsBounded L R one)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (range : Γ ⊢[PRAAx] le (p+k) (length L)) :
    Γ ⊢[PRAAx] bounded (qprod (offB differenceBody) k (pairT p (differenceData L z))) (pw (R+R) k) one := by
  have caps : Γ ⊢[PRAAx] factorsBounded (offB differenceBody) k (pairT p (differenceData L z)) (R+R) one := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
    have rs : Δ ⊢[PRAAx] le (sh p+sh k) (length (sh L)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, PTm.subst_add, Foundations.SequenceComposition.subst_length]
        using range.shift.wk
    have ps : Δ ⊢[PRAAx] pointsBounded (sh L) (sh R) one := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_pointsBounded, PTm.subst_succ, PTm.subst_zero] using points.shift.wk
    have here : Δ ⊢[PRAAx] le (succ (var 0)) (sh k) := Prf.hyp0
    have step : Δ ⊢[PRAAx] lt (sh p+var 0) (sh p+sh k) :=
      le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (sh p) here)
    have index := lt_of_lt_of_le step rs
    have productRadius := bounded_difference_one (GaussianRationalMetric.shift_bounded_one hz).wk
      (point_bound_at (sh L) (sh R) one (sh p+var 0) ps index)
    have e := (offset_at (Γ := Δ) differenceBody (sh p) (var 0) (differenceData (sh L) (sh z))).eqTrans
      (difference_body_at (sh L) (sh z) (sh p+var 0))
    simpa only [Δ, sh, Syn.shift, subst_pairT, subst_differenceData, PTm.subst_add, PTm.subst_succ, PTm.subst_zero] using
      bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) productRadius
  exact bound_congr (.eqRefl _) (.eqRefl _) (GaussianPolynomialPerturbation.one_power k)
    (uniform_product_bound _ _ _ _ _ (le_refl one) caps)

private theorem difference_prefix_bound (L z R k : PTm n) (points : Γ ⊢[PRAAx] pointsBounded L R one)
    (hz : Γ ⊢[PRAAx] bounded z R one) (range : Γ ⊢[PRAAx] le k (length L)) :
    Γ ⊢[PRAAx] bounded (differenceProduct L z k) (pw (R+R) k) one := by
  let d := differenceData L z
  let p := qprod (offB differenceBody) k (pairT zero d)
  have eq : Γ ⊢[PRAAx] differenceProduct L z k ≐ p :=
    (product_index_congr differenceBody (zero_add k).eqSymm (.eqRefl d)).eqTrans
      ((product_split differenceBody zero k d).eqTrans
        ((qmul_congr (product_zero _ _) (.eqRefl p)).eqTrans
          ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
            (qmul_one_right _ (GaussianRationalFiniteProduct.product_canonical _ _ _)))))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (difference_window_bound L z R zero k points hz (le_congr (zero_add k).eqSymm (.eqRefl _) range))

def gapDenominator (m R H : PTm n) : PTm n :=
  let Q := pw (R+R) m
  H*((Q*Q)*Q)

/-- A positive lower derivative bound at the later sampled root
gives a uniform lower bound on the distance to each earlier root. -/
theorem gap_at_from_derivative (L m R H i j : PTm n)
    (hL : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (points : Γ ⊢[PRAAx] pointsBounded L R one)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] lt i j)
    (hDer : Γ ⊢[PRAAx] lower (derivative (reconstruct L m m) (entry L j)) one H) :
    Γ ⊢[PRAAx] lower (qsub (entry L j) (entry L i)) one (gapDenominator m R H) := by
  let y := entry L j
  let d := differenceData L y
  let s := monus j (succ i)
  let F := qsub y (entry L i)
  let P := differenceProduct L y i
  let Q := qprod (offB differenceBody) s (pairT (succ i) d)
  let S := evaluate (suffix L m (succ j)) y
  let W := pw (R+R) m
  have range := lt_congr (.eqRefl _) hL.eqSymm hj
  have hy := point_bound_at L R one j points range
  have split : Γ ⊢[PRAAx] j ≐ succ i+s := eq_add_of_le hij
  have prefixSplit : Γ ⊢[PRAAx] differenceProduct L y j ≐ qmul (qmul P F) Q :=
    (product_index_congr differenceBody split (.eqRefl d)).eqTrans
      ((product_split differenceBody (succ i) s d).eqTrans (qmul_congr (difference_succ L y i) (.eqRefl Q)))
  have original := GaussianReconstructedDerivativeAtRoot.reconstructed_derivative_at_root L m j hj
  have code : Γ ⊢[PRAAx] derivative (reconstruct L m m) y ≐ qmul F (qmul (qmul P Q) S) :=
    original.eqTrans ((qmul_congr prefixSplit (.eqRefl S)).eqTrans
      ((qmul_congr ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative P F) (.eqRefl Q)).eqTrans
        (qmul_associative F P Q)) (.eqRefl S)).eqTrans (qmul_associative F (qmul P Q) S)))
  have pos : Γ ⊢[PRAAx] le one (R+R) := le_trans hR (le_add_right _ _)
  have pwpos : Γ ⊢[PRAAx] le one W := pw_one_le pos m
  have bp := difference_prefix_bound L y R i points hy (le_trans (le_of_lt hij) (le_of_lt range))
  have bs : Γ ⊢[PRAAx] le (succ i+s) (length L) := le_congr split (.eqRefl _) (le_of_lt range)
  have bq := difference_window_bound L y R (succ i) s points hy bs
  have suffixCap := suffix_value_bound L m y (succ j) R hL points hy
  have enlarge (a v : PTm n) (hr : Γ ⊢[PRAAx] le v m) (b : Γ ⊢[PRAAx] bounded a (pw (R+R) v) one) :
      Γ ⊢[PRAAx] bounded a W one :=
    bounded_radius_mono_one (GaussianFactorBudget.power_monotone_length (R+R) v m pos hr) b
  have bi := le_trans (le_of_lt hij) (le_of_lt hj)
  have bTail := le_trans (Common.monus_le_self j (succ i)) (le_of_lt hj)
  have bSuffix : Γ ⊢[PRAAx] le (remaining m (succ j)) m := Common.monus_le_self _ _
  have cap := bounded_product_one (bounded_product_one (enlarge P i bi bp) (enlarge Q s bTail bq))
    (enlarge S (remaining m (succ j)) bSuffix suffixCap)
  exact lower_of_bounded_cofactor F _ H _ hH (positive_product _ _ (positive_product _ _ pwpos pwpos) pwpos)
    (lower_congr code (.eqRefl _) (.eqRefl _) hDer) cap

def derivativeFloors (L m H : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ lower
    (derivative (reconstruct (Syn.shift L) (Syn.shift m) (Syn.shift m)) (entry (Syn.shift L) (var 0))) one (Syn.shift H))

ipra_subst gapDenominator
ipra_subst derivativeFloors [Syn.subst_shift, Syn.shift_subst]

private theorem derivative_floor_at (L m H j : PTm n) (h : Γ ⊢[PRAAx] derivativeFloors L m H)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lower (derivative (reconstruct L m m) (entry L j)) one H := by
  have p : Γ ⊢[PRAAx] lt j m ⟶ lower (derivative (reconstruct L m m) (entry L j)) one H := by
    simpa only [derivativeFloors, Fm.subst_imp, subst_lt, GaussianRationalLowerBounds.subst_lower,
      GaussianRationalHornerDerivative.subst_evaluate, GaussianRationalReconstruction.subst_reconstruct,
      Foundations.MasterCertificate.subst_entry, Syn.inst_zero, Syn.subst_var, Syn.subst_inst_shift,
      PTm.subst_succ, PTm.subst_zero] using h.allE j
  exact p.impE hj

/-- Uniform floors on the actual reconstructed derivatives give the
standard separation predicate for the same sampled root list. -/
theorem separation_from_derivative_floors (L m R H : PTm n)
    (hL : Γ ⊢[PRAAx] length L ≐ m) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (points : Γ ⊢[PRAAx] pointsBounded L R one) (floors : Γ ⊢[PRAAx] derivativeFloors L m H) :
    Γ ⊢[PRAAx] GaussianRationalSeparatedDeflation.separation L (gapDenominator m R H) := by
  refine .allI (.allI (.impI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt i j :: lt j (length (sh L)) :: (Γ.map Fm.shift).map Fm.shift
  have len : Δ ⊢[PRAAx] length (sh L) ≐ sh m := by
    simpa only [Δ, sh, i, j, Fm.shift, Syn.shift, Fm.subst_eq, Foundations.SequenceComposition.subst_length]
      using hL.shift.shift.wk.wk
  have ps : Δ ⊢[PRAAx] pointsBounded (sh L) (sh R) one := by
    simpa only [Δ, sh, i, j, Fm.shift, Syn.shift, subst_pointsBounded, PTm.subst_succ, PTm.subst_zero]
      using points.shift.shift.wk.wk
  have fl : Δ ⊢[PRAAx] derivativeFloors (sh L) (sh m) (sh H) := by
    simpa only [Δ, sh, i, j, Fm.shift, Syn.shift, subst_derivativeFloors] using floors.shift.shift.wk.wk
  have bound : Δ ⊢[PRAAx] lt j (sh m) := lt_congr (.eqRefl _) len Prf.hyp1
  simpa only [Δ, sh, i, j, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, Foundations.SequenceComposition.subst_length,
    subst_gapDenominator, GaussianRationalLowerBounds.lower, GaussianNameReciprocal.lower] using
    gap_at_from_derivative (sh L) (sh m) (sh R) (sh H) i j len
      (Order.shift_one_le (Order.shift_one_le hR)).wk.wk (Order.shift_one_le (Order.shift_one_le hH)).wk.wk
      ps bound Prf.hyp0 (derivative_floor_at (sh L) (sh m) (sh H) j fl bound)

end LeanProofs.IPRA.Analysis.GaussianReconstructedRootSeparation
