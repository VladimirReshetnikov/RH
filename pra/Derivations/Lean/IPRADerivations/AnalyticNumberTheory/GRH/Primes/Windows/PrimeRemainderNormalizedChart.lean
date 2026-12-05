import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail

/-! Normalize a chart at a new center by translating its actual Horner
polynomial and dilating by its explicit distance budget to the unit circle.
The uniform coefficient cap is independent of the chart degree. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (evaluate canonical qadd qmul positive_product)
open GaussianRationalMetric (bounded boundedSyntax subst_bounded)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianRationalReciprocal (bounded_power bounded_product bound_congr)
open GaussianRationalSyntheticDivision (quotient quotient_length quotient_lookup)
open GaussianRationalTranslation (translated translated_length translated_lookup translation_evaluation)
open GaussianRationalTranslationStages (stage stage_zero stage_succ stage_length remaining)
open GaussianRationalPolynomialDilation (dilated dilated_lookup dilated_length dilation_evaluation)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def stageCap (M p j : PTm n) : PTm n := M*pw (succ p) j

ipra_subst stageCap

private def stageBounds (C d z M p j : PTm n) : Fm PTm n :=
  le j d ⟶ coefficientBounds (stage C d z j) (stageCap M p j)

ipra_subst stageBounds [subst_coefficientBounds]

private def stageSyntax (C d z M p j : PTm n) : BFm n :=
  .imp (.le j d) (.all (length (stage C d z j))
    (boundedSyntax (entry (Syn.shift (stage C d z j)) (var 0)) (Syn.shift (stageCap M p j)) one))

private theorem stage_formula (C d z M p j : PTm n) :
    formula (stageSyntax C d z M p j) = stageBounds C d z M p j := by
  simp only [stageSyntax,formula,BFm.le,stageBounds,coefficientBounds,
    GaussianMonicResidualRadius.euclideanCoefficientBounds,GaussianRationalMetric.bounded_formula,
    show Syn.shift (length (stage C d z j)) = length (Syn.shift (stage C d z j)) by simp [Syn.shift]]
  rfl

private theorem stage_step (C d z M p j : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] bounded z p (succ p))
    (old : Γ ⊢[PRAAx] stageBounds C d z M p j) :
    Γ ⊢[PRAAx] stageBounds C d z M p (succ j) := by
  refine .impI (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let r := sh j
  let S := stage (sh C) (sh d) (sh z) r
  let T := stage (sh C) (sh d) (sh z) (succ r)
  let Δ := lt i (length T) :: (le (succ j) d :: Γ).map Fm.shift
  have hls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hl.wk.shift.wk
  have zs : Δ ⊢[PRAAx] bounded (sh z) (sh p) (succ (sh p)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ] using hz.wk.shift.wk
  have old' : Δ ⊢[PRAAx] stageBounds (sh C) (sh d) (sh z) (sh M) (sh p) r := by
    simpa only [Δ,r,sh,Fm.shift,Syn.shift,subst_stageBounds] using old.wk.shift.wk
  have hj : Δ ⊢[PRAAx] le (succ r) (sh d) := by
    simpa only [Δ,r,sh,List.map_cons,Fm.shift,Syn.shift,subst_le,PTm.subst_succ] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (le (succ j) d).shift)
  have jlive := le_trans (le_succ_self r) hj
  have ls := stage_length (sh C) (sh d) (sh z) r hls jlive
  have cs : Δ ⊢[PRAAx] coefficientBounds S (stageCap (sh M) (sh p) r) := .impE old' jlive
  have qt : Δ ⊢[PRAAx] T ≐ quotient S (sh z) (remaining (sh d) r) := stage_succ _ _ _ _
  have ilive : Δ ⊢[PRAAx] lt i (remaining (sh d) r) :=
    lt_congr (.eqRefl _) ((congrFst qt).eqTrans (quotient_length _ _ _)) Prf.hyp0
  have ipre : Δ ⊢[PRAAx] le (succ i) (length S) :=
    le_congr (.eqRefl _) ls.eqSymm (le_trans ilive (le_succ_self _))
  have cap : Δ ⊢[PRAAx] stageCap (sh M) (sh p) r*succ (sh p) ≐ stageCap (sh M) (sh p) (succ r) :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl (sh M)) (pw_succ _ _).eqSymm)
  have read := (entry_congr qt (.eqRefl i)).eqTrans (quotient_lookup S (sh z) (remaining (sh d) r) i ilive)
  simpa only [Δ,i,r,T,sh,Syn.shift,GaussianRationalTranslationStages.subst_stage,subst_stageCap,PTm.subst_succ] using
    bound_congr read.eqSymm cap (.eqRefl _) (GaussianContractiveHornerTail.prefix_bound S (sh z)
      (stageCap (sh M) (sh p) r) (sh p) (succ i) cs zs ipre)

private theorem stage_cap (C d z M p j : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] bounded z p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] coefficientBounds (stage C d z j) (stageCap M p j) := by
  let sh (x : PTm n) := Syn.shift x
  have base : Γ ⊢[PRAAx] stageBounds C d z M p zero := by
    refine .impI (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    have ps : Syn.shift (stage C d z zero) = stage (sh C) (sh d) (sh z) zero := by simp [sh,Syn.shift]
    have ms : Syn.shift (stageCap M p zero) = stageCap (sh M) (sh p) zero := by simp [sh,Syn.shift]
    rw [ps,ms]
    let Δ := lt i (length (stage (sh C) (sh d) (sh z) zero)) :: (le zero d :: Γ).map Fm.shift
    have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.wk.shift.wk
    have e := stage_zero (Γ := Δ) (sh C) (sh d) (sh z)
    have cap : Δ ⊢[PRAAx] sh M ≐ stageCap (sh M) (sh p) zero :=
      ((congrMul (.eqRefl _) (pw_zero _)).eqTrans (Common.mul_one_right _)).eqSymm
    exact bound_congr (entry_congr e.eqSymm (.eqRefl _)) cap (.eqRefl _)
      (coefficient_at _ _ _ cs (lt_congr (.eqRefl _) (congrFst e) Prf.hyp0))
  have ls : Γ.map Fm.shift ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hl.shift
  have zs : Γ.map Fm.shift ⊢[PRAAx] bounded (sh z) (sh p) (succ (sh p)) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ] using hz.shift
  let A := stageBounds (sh C) (sh d) (sh z) (sh M) (sh p) (var 0)
  have all : Γ ⊢[PRAAx] .all A := by
    let S := stageSyntax (sh C) (sh d) (sh z) (sh M) (sh p) (var 0)
    have f : formula S = A := stage_formula _ _ _ _ _ _
    rw [← f]
    refine induction_of_formula S f ?_ ?_
    · simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
    · simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using
        stage_step (Γ := A :: Γ.map Fm.shift) (sh C) (sh d) (sh z) (sh M) (sh p) (var 0) ls.wk zs.wk
          (Prf.hyp0 : A :: Γ.map Fm.shift ⊢[PRAAx] A)
  have r : Γ ⊢[PRAAx] stageBounds C d z M p j := by
    simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  exact .impE r hj

def normalized (C d z p : PTm n) : PTm n :=
  dilated (translated C d z) d (radiusPoint one (succ p))

ipra_subst normalized [GaussianRationalPolynomialDilation.subst_dilated,GaussianRationalTranslation.subst_translated,
  GaussianDominantPairAlgebra.subst_radiusPoint]

theorem normalized_length (C d z p : PTm n) : Γ ⊢[PRAAx] length (normalized C d z p) ≐ succ d :=
  dilated_length _ _ _

theorem normalized_evaluation (C d z p u : PTm n) (hl : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (normalized C d z p) u ≐ evaluate C (qadd z (qmul (radiusPoint one (succ p)) u)) :=
  (dilation_evaluation _ _ _ _ (translated_length C d z)).eqTrans (translation_evaluation _ _ _ _ hl)

private theorem normalized_row (C d z M p i : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] bounded z p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] bounded (entry (normalized C d z p) i) (M*succ p) one := by
  let k := monus d i
  let S := stage C d z k
  let R := radiusPoint one (succ p)
  let P := pw (succ p) k
  have hk : Γ ⊢[PRAAx] le k d := Common.monus_le_self _ _
  have cs := stage_cap C d z M p k hl hz hC hk
  have v := GaussianContractiveHornerTail.prefix_bound S z (stageCap M p k) p (length S) cs hz (le_refl _)
  have hR : Γ ⊢[PRAAx] le one (succ p) := Common.one_le_succ p
  have hp : Γ ⊢[PRAAx] le one P := pw_one_le hR k
  have pow := bounded_power R one (succ p) k hR (radius_bounded one (succ p) hR)
  have pow' := bound_congr (.eqRefl _) (pw_base_one k) (.eqRefl _) pow
  have raw := bounded_product (evaluate S z) (GaussianRationalReciprocal.power R k)
    (stageCap M p k*succ p) one one P (le_refl _) hp v pow'
  have exactBudget : Γ ⊢[PRAAx] le ((stageCap M p k*succ p)*one*one) ((M*succ p)*(one*P)) := by
    dsimp only [stageCap,P]
    exact le_of_eq_add (d := zero) (by ipra_ring)
  have bnd := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product one P (le_refl _) hp) (le_refl one) exactBudget raw
  have e := (dilated_lookup (translated C d z) d R i hi).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (translated_lookup C d z i hi) (.eqRefl _))
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) bnd

/-- Translating by z and then dilating by 1/(p+1) pays exactly for the
successive synthetic divisions when |z| ≤ p/(p+1). -/
theorem normalized_coefficients (C d z M p : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] bounded z p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (normalized C d z p) (M*succ p) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (normalized (sh C) (sh d) (sh z) (sh p))) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hl.shift.wk
  have zs : Δ ⊢[PRAAx] bounded (sh z) (sh p) (succ (sh p)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ] using hz.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift.wk
  have live : Δ ⊢[PRAAx] le i (sh d) := Order.le_of_lt_succ (lt_congr (.eqRefl _) (normalized_length _ _ _ _) Prf.hyp0)
  simpa only [Δ,i,sh,Syn.shift,PTm.subst_mul,PTm.subst_succ,subst_normalized] using
    normalized_row (sh C) (sh d) (sh z) (sh M) (sh p) i ls zs cs live


open GaussianRationalTravelScaling (radius inverse ratio inverse_radius)

/-- Start from the actual original coefficient chart at radius (p+1)/B
and evaluate after recentering at z with physical scale 1/B. -/
def physicalChart (C d z p B : PTm n) : PTm n :=
  normalized (dilated C d (radius (succ p) B)) d (ratio (succ p) B z) p

theorem physical_chart_length (C d z p B : PTm n) :
    Γ ⊢[PRAAx] length (physicalChart C d z p B) ≐ succ d := normalized_length _ _ _ _

set_option maxHeartbeats 200000 in
theorem physical_chart_coefficients (C d z M p B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z p B)
    (hC : Γ ⊢[PRAAx] coefficientBounds (dilated C d (radius (succ p) B)) M) :
    Γ ⊢[PRAAx] coefficientBounds (physicalChart C d z p B) (M*succ p) := by
  let A := succ p
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ p
  have b : Γ ⊢[PRAAx] bounded (ratio A B z) p A :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (positive_product A B hA hB)
      hA (le_of_eq_add (d := zero) (by ipra_ring))
      (bounded_product _ _ _ _ _ _ hA hB (radius_bounded B A hA) hz)
  exact normalized_coefficients (dilated C d (radius A B)) d (ratio A B z) M p
    (dilated_length C d (radius A B)) b hC

set_option maxHeartbeats 200000 in
theorem physical_chart_evaluation (C d z p B u : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (physicalChart C d z p B) u ≐ evaluate C (qadd z (qmul (radiusPoint one B) u)) := by
  let A := succ p
  let r := radius A B
  let ir := inverse A B
  let v := radiusPoint one A
  let y := qadd (ratio A B z) (qmul v u)
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ p
  have ei := (GaussianRationalPowerAlgebra.qmul_commutative (Γ := Γ) r ir).eqTrans (inverse_radius A B hA hB)
  have r0 := GaussianRationalInvertibleNorm.qmul_roundtrip r ir z ei hz
  have scale : Γ ⊢[PRAAx] qmul r v ≐ radiusPoint one B :=
    (GaussianDominantPairAlgebra.radius_multiply A B one A hB hA).eqTrans
      ((GaussianDominantPairAlgebra.radius_congr (mul_comm A one) (.eqRefl _)).eqTrans
        (GaussianEulerIncompleteFactorialDenominator.radius_rescale one B A hB hA))
  have r1 : Γ ⊢[PRAAx] qmul r (qmul v u) ≐ qmul (radiusPoint one B) u :=
    (GaussianReciprocalHorner.qmul_associative r v u).eqSymm.eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr scale (.eqRefl u))
  have read : Γ ⊢[PRAAx] qmul r y ≐ qadd z (qmul (radiusPoint one B) u) :=
    (GaussianRationalCoefficientScaling.qmul_add r (ratio A B z) (qmul v u)).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr r0 r1)
  have base : Γ ⊢[PRAAx] evaluate (physicalChart C d z p B) u ≐ evaluate (dilated C d r) y :=
    normalized_evaluation (dilated C d r) d (ratio A B z) p u (dilated_length C d r)
  have pull : Γ ⊢[PRAAx] evaluate (dilated C d r) y ≐ evaluate C (qmul r y) :=
    dilation_evaluation C d r y hl
  exact base.eqTrans (pull.eqTrans (GaussianRationalTranslation.evaluate_congr (.eqRefl C) read))

set_option maxHeartbeats 200000 in
theorem physical_chart_center (C d z p B : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (physicalChart C d z p B) GaussianRationalHorner.qzero ≐ evaluate C z :=
  (physical_chart_evaluation C d z p B _ hl hB hz).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl _)
      ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_zero_right _)).eqTrans
        (GaussianRationalLinearProduct.qadd_zero_right z hz)))


/-- At the normalized query B/a³ the chart reads exactly the original
physical query z+1/a³. -/
theorem physical_chart_cubic_mesh (C d z p B a : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (physicalChart C d z p B) (radiusPoint B (pw a (num 3))) ≐
      evaluate C (qadd z (radiusPoint one (pw a (num 3)))) := by
  let L := pw a (num 3)
  have hL := pw_one_le ha (num 3)
  have r : Γ ⊢[PRAAx] qmul (radiusPoint one B) (radiusPoint B L) ≐ radiusPoint one L :=
    (GaussianDominantPairAlgebra.radius_multiply one B B L hB hL).eqTrans
      ((GaussianDominantPairAlgebra.radius_congr (.eqRefl (one*B)) (mul_comm B L)).eqTrans
        (GaussianEulerIncompleteFactorialDenominator.radius_rescale one L B hL hB))
  exact (physical_chart_evaluation C d z p B (radiusPoint B L) hl hB hz).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl C) (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl z) r))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedChart
