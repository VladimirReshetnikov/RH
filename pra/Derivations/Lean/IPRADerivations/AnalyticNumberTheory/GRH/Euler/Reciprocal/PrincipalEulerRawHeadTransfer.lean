import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerHeadFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalDyadicPoleCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision

/-! Transfer the Euler lower bound to an independently specified principal
root clock and prefix length. Only the first 4^t terms need changing clocks;
the tail at the new clock uses the absolute estimate at Re(s)≥3/2. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRawHeadTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open ComplexQuarticVariation (weightedPhase)
open PrincipalTaylorCommonHead (unitTable unitSample unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open CorrectedCharacterScheduledTail (tableData body_at subst_tableData)
open CorrectedCharacterWeightedTail (body)
open GaussianDyadicRowTail (cutoff)
open GaussianDyadicHyperbolaTail (threshold)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refining the root sampling clock of the original principal head costs
at most 3X/2^K, at fixed phase precision. -/
theorem clocks (X q K K' p a b tp tn den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (later : Γ ⊢[PRAAx] le K K') :
    Γ ⊢[PRAAx] distanceBounded (rawHead X q K' p a b tp tn den) (rawHead X q K p a b tp tn den)
      (X*num 3) (unit K) := by
  let x (k : PTm n) := tableData (unitTable q) q k p a b tp tn den
  refine sum_distance body body X (x K') (x K) (num 3) (unit K) (unit_positive K) (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have chi : Δ ⊢[PRAAx] bounded (unitSample (sh q) (succ i)) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  let y (k : PTm (n+1)) := tableData (unitTable (sh q)) (sh q) k (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)
  have read (k : PTm (n+1)) : Δ ⊢[PRAAx] inst2 body i (y k) ≐ qmul (unitSample (sh q) (succ i))
      (weightedPhase k (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (succ i)) :=
    (body_at (unitTable (sh q)) (sh q) k (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i).eqTrans
      (qmul_congr (unit_table_at _ _ (Common.pos_of_one_le (Order.shift_one_le hq).wk)) (.eqRefl _))
  have row := RawCharacterWeightPrecision.weighted_phase_later (Γ := Δ) (sh K) (sh K') (sh p) (sh a) (sh b) (sh tp)
    (sh tn) (sh den) (succ i) (Order.shift_one_le hb).wk (Order.shift_le later).wk
    (.andI (Common.one_le_succ i) (Order.shift_one_le hd).wk)
  simpa only [x,y,Δ,i,sh,Syn.shift,subst_tableData,subst_unitTable,PTm.subst_num,subst_unit] using
    distance_congr (read (sh K')).eqSymm (read (sh K)).eqSymm (one_mul _) (.eqRefl _)
      (distance_mul_left_one (unit_positive (sh K)) chi row)

/-- An arbitrary sufficiently precise root clock, and every sufficiently
late prefix at that clock, give a fixed lower bound for the actual head. -/
theorem three_halves (M q K p a b tp tn den t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hg : Γ ⊢[PRAAx] le (num 3*b) (two*a)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (shell : Γ ⊢[PRAAx] le (num 16384) (unit t)) :
    let X := cutoff two t
    (Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision X (num 8)) p) →
    (Γ ⊢[PRAAx] le (threshold two two two) X) → (Γ ⊢[PRAAx] le X M) →
    (Γ ⊢[PRAAx] le ((X*num 3)*num 1024) (unit K)) →
    (Γ ⊢[PRAAx] lower (rawHead M q K p a b tp tn den) one (num 1024)) := by
  intro X prec span len paid
  let K' := RetainedMobiusCutoffInverse.rootClock X K p a b tp tn den
  let M' := rawHead M q K p a b tp tn den
  let V := rawHead X q K p a b tp tn den
  let U := rawHead X q K' p a b tp tn den
  have h1024 : Γ ⊢[PRAAx] le one (num 1024) := Common.one_le_succ _
  have hx : Γ ⊢[PRAAx] le one X := unit_positive _
  have margin : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap two a b := .andI
    (mul_le_cancel (le_trans (by ipra_le sl (zero_le b) : Γ ⊢[PRAAx] le (two*b) (num 3*b)) hg)) hg
  have val := PrincipalEulerHeadFloor.three_halves q X K p a b tp tn den hq hx hb hd hg hp prec span
  have low : Γ ⊢[PRAAx] lower U ((one+one)+one) (num 1024) :=
    lower_weaken _ _ _ _ _ h1024 (Common.one_le_succ (num 287)) (le_of_eq_add (d := num 160) (by ipra_ring)) val
  have retime := clocks X q K K' p a b tp tn den hq hb hd (RetainedMobiusCutoffInverse.pays_floor _ _ _ _ _ _ _ _)
  have err := distance_radius_mono U V _ _ one (num 1024) (unit_positive K) h1024
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) retime
  have fixed := lower_after_error U V (one+one) one (num 1024) (le_refl one) h1024 low err
  have tail := PrincipalWeightedDyadicRows.raw_tail q K p a b tp tn den two M t hq hp hb margin hd Common.one_le_two len
  have width : Γ ⊢[PRAAx] (two*(two*unit two))*num 1024 ≐ (num 16384 : PTm n) :=
    (congrMul (congrMul (.eqRefl two) (congrMul (.eqRefl two) (pw_numeral 2 2))) (.eqRefl _)).eqTrans (by ipra_ring)
  have near := distance_radius_mono M' V _ _ one (num 1024) (unit_positive t) h1024
    (le_congr width.eqSymm (one_mul _).eqSymm shell) tail
  exact lower_after_error V M' one one (num 1024) (le_refl one) h1024 fixed (distance_symmetric _ _ _ _ h1024 near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRawHeadTransfer
