import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainLogMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLossCharge

/-! The exceptional finite-place loss fits under the original
one-prime allowance on the same mesh as the signed gain. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchFiniteLevel

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleMultiple (weightBaseHorizon)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderCofinalWeightBase (selected_weight_base)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchLevelReadback (log_mono)
open TerminalGainCofinalSource (data)
open TerminalGainLogMesh (integer_log_le)
open TerminalOriginalPrimeLoss (level denominator)
open TerminalOriginalPrimeLossCharge (unitCharge)
open private log_lower from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem log_budget (b p m M L B L₀ : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le p (pw b (num 25*m)))
    (paid : Γ ⊢[PRAAx] le (M*pw b (num 25*m)) L)
    (base : Γ ⊢[PRAAx] le (b*B) (fact L₀))
    (large : Γ ⊢[PRAAx] le (num 16*fact L₀) (logNum B (fact L₀) b)) :
    let F := fact L
    let F₀ := fact L₀
    Γ ⊢[PRAAx] le (F₀*logNum M F p) (num 50*m*F*logNum B F₀ b) := by
  intro F F₀
  let H := pw b (num 25*m)
  have exp : Γ ⊢[PRAAx] le one (num 25*m) := by ipra_pos [hm]
  have move := le_trans (le_trans (mul_le_mul_left M (le_base_pw exp)) paid)
    (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L)
  have dist := integer_log_le b M B L L₀ one hb hM hB hB
    (le_congr ((Common.mul_one_right _).eqTrans (mul_comm _ _)).eqSymm (.eqRefl _) move)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) base)
  have step : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM))
      (Division.mul_quo_le (Common.pos_of_one_le hM))
  have mesh : Γ ⊢[PRAAx] le (F₀*(logNum M F b+quo F M)) (two*F*logNum B F₀ b) := by
    ipra_le! with [dist,mul_le_mul_left F₀ step,mul_le_mul_left F large] using [F,F₀]
  have pLog := le_trans (log_mono M F p H (pw_one_le hb _) cap)
    (harmonic_log_numerator_pow_bounds hM hb paid).andE₂
  change Γ ⊢[PRAAx] le (logNum M F p) (num 25*m*(logNum M F b+quo F M)) at pLog
  exact le_trans (mul_le_mul_left F₀ pLog)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 25*m) mesh))

private theorem level_budget (N m f x b B D P C F : PTm n)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (small : Γ ⊢[PRAAx] le (D*P) (num 50*m*F*B))
    (base : Γ ⊢[PRAAx] le (num 16*D) B)
    (far : Γ ⊢[PRAAx] le (num 16*F) C) :
    Γ ⊢[PRAAx] le (two*(level N m f b D*P)) (unitCharge f (x*b) B C*fact N) := by
  let common := fact N*f*x*b*(D*F*B)
  have gain := mul_le_mul_left (num 8*fact N*D*m*f*b) small
  have cap : Γ ⊢[PRAAx] le (two*(level N m f b D*P)) (num 400*fact N*D*(m*m)*f*b*F*B) :=
    le_congr (by unfold level denominator; ipra_ring) (by ipra_ring) gain
  have top : Γ ⊢[PRAAx] le (num 400*fact N*D*(m*m)*f*b*F*B) (num 1600*common) :=
    le_congr (by ipra_ring) (by dsimp only [common]; ipra_ring)
      (mul_le_mul_left (num 400*fact N*D*f*b*F*B) hm)
  have bottom : Γ ⊢[PRAAx] le (num 2048*common) (unitCharge f (x*b) B C*fact N) :=
    le_congr (by dsimp only [common]; ipra_ring) (by unfold unitCharge; ipra_ring)
      (mul_le_mul_left (num 8*fact N*f*x*b*B) (Common.mul_le_mul base far))
  exact le_trans cap (le_trans top
    (le_trans (mul_le_mul_right common (show Γ ⊢[PRAAx] le (num 1600) (num 2048) by ipra_le!)) bottom))

variable {Δ : List (Fm PTm 1)}

/-- The exact exceptional source row uses at most half of its
allocated one-prime charge at the cofinal data. -/
theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (cap : let z := data s x t B P
      Δ ⊢[PRAAx] le P (pw z.base (num 25*z.lifts)))
    (paid : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B P
    let F := fact L
    Δ ⊢[PRAAx] le (two*(level z.far z.lifts z.placeCount z.base z.baseLogDen*logNum M F P))
      (unitCharge z.placeCount (x*z.base) z.baseLogNum (logNum M F z.far)*fact z.far) := by
  intro z F
  let config := atNear s x t
  let a := config.geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let q := z.conductor
  let b := z.base
  let m := z.lifts
  let H := weightBaseHorizon B N
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
  have hx := scales.andE₁
  have rank := admissible_rank_bounds x hx
  have hm : Δ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have Nwide : Δ ⊢[PRAAx] le (pw two (num 34)) N :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (show Δ ⊢[PRAAx] le (num 34) (num 62501) by ipra_le!)
        (le_trans cfd.andE₁ (le_base_pw Common.one_le_two))))
      cfd.andE₂.andE₂.andE₂.andE₁
  have hb := le_trans (Common.one_le_succ (num 4)) scales.andE₂.andE₂.andE₂.andE₁
  have Nb : Δ ⊢[PRAAx] le N b :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) scales.andE₂.andE₂.andE₁
  have weights := selected_weight_base s x t u c a B q srcF srcG baseLarge ratio.andE₁ (le_refl a)
    ratio.andE₂ hB cfd.andE₂.andE₁ cfd.andE₂.andE₂.andE₁
  have base : Δ ⊢[PRAAx] le (B*b) (fact H) := le_trans weights.andE₂.andE₂.andE₂.andE₁
    (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact H)
  have largeB := log_lower B (fact H) b hB (le_trans Nwide Nb) base
  have Mfar : Δ ⊢[PRAAx] le (M*N) F :=
    le_trans (mul_le_mul_left M (le_trans Nb (le_base_pw (show Δ ⊢[PRAAx] le one (num 25*m) by ipra_pos [hm]))))
      (le_trans paid (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have largeN := log_lower M F N hM Nwide Mfar
  have logP := log_budget b P m M L B H hb hm hM hB cap paid
    (le_congr (mul_comm _ _) (.eqRefl _) base) largeB
  exact level_budget N m z.placeCount x b z.baseLogNum z.baseLogDen (logNum M F P) (logNum M F N) F
    rank.andE₂.andE₁ logP largeB largeN

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchFiniteLevel
