import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRounding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainLogMesh

/-! Compare the base logarithm and the log at the final determinant
mesh. The clocks are independent. The same cubic terminal unit prices
the original loss, the rounding cost and the later cubic-log error. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeLog

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleMultiple (weight_base_window weightBaseHorizon)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalAmountReserve (level)
open TerminalGainCofinalSource (data)
open TerminalGainLogMesh (integer_log_le)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (window)
open TerminalRateVolumeScale (cube)

variable {Γ : List (Fm PTm 1)}

private theorem costs (D f g x b Z J F A R ℓ : PTm 1)
    (mass : Γ ⊢[PRAAx] le one (g*x)) (count : Γ ⊢[PRAAx] f ≐ g)
    (hZ : Γ ⊢[PRAAx] le one Z) (hJ : Γ ⊢[PRAAx] le Z J)
    (scale : Γ ⊢[PRAAx] D*g*(x*b)*(J*J*J) ≐ ℓ*(Z*Z*Z))
    (mesh : Γ ⊢[PRAAx] le (num 4*Z*A) (num 5*F*J))
    (round : Γ ⊢[PRAAx] le R (b*F)) :
    Γ ⊢[PRAAx] le (D*f*(x*b)*pw A (num 3)) (two*ℓ*(F*F*F)) ⋏ le (D*R) (ℓ*F) := by
  have hz := Common.one_le_mul _ _ (Common.one_le_mul _ _ hZ hZ) hZ
  have room : Γ ⊢[PRAAx] le (D*b) ℓ := by
    have widen := mul_le_mul_left (D*b) mass
    have powers := Common.mul_le_mul (Common.mul_le_mul hJ hJ) hJ
    apply Common.mul_cancel_le hz
    exact le_congr (by ipra_ring) ((show Γ ⊢[PRAAx] D*b*(g*x)*(J*J*J) ≐
        D*g*(x*b)*(J*J*J) by ipra_ring).eqTrans (scale.eqTrans (mul_comm _ _)))
      (Common.mul_le_mul widen powers)
  refine .andI ?_ (le_trans (mul_le_mul_left D round)
    (le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right F room)))
  apply Common.mul_cancel_le hz
  apply Common.mul_cancel_le (Common.one_le_succ (num 63))
  ipra_rw [cube A,count]
  have logs := Common.mul_le_mul (Common.mul_le_mul mesh mesh) mesh
  have paid := mul_le_mul_left (D*g*(x*b)) logs
  have cap := congrMul scale (Prf.eqRefl (num 125*(F*F*F)))
  ipra_le! with [paid,cap]

theorem tight (s : Inputs) (x t B p M L : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (win : Γ ⊢[PRAAx] window (data s x t B p))
    (fit : let z := data s x t B p
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B p
    let D := denominator s x t B
    let ℓ := level s x t B
    let Z := z.baseLogDen
    let J := z.baseLogNum
    let f := fullCount s.leftModulus x
    let a := x*z.base
    let F := fact L
    let A := logNum M F z.base
    let R := z.far*(z.far*F)+logNum M F p
    Γ ⊢[PRAAx] le (D*f*a*pw A (num 3)) (two*ℓ*(F*F*F)) ⋏ le (D*R) (ℓ*F) ⋏
      le (D*z.placeCount*a*(J*J*J)) (ℓ*(Z*Z*Z)) := by
  intro z D ℓ Z J f a F A R
  let b := z.base
  let N := z.far
  let H := weightBaseHorizon B N
  ipra_rcases far_cutoff_guards s x t srcF srcG large as ⟨hN,hq,supported⟩
  have logs := TerminalLogReserve.log_reserve B z.conductor N hB hq hN supported
  have base := (weight_base_window z.conductor N hq (le_trans Common.one_le_two hN) supported).andE₂
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le Common.one_le_two _) base.andE₁
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have old : Γ ⊢[PRAAx] le (b*B*one) Z :=
    le_congr ((mul_comm B b).eqTrans (Common.mul_one_right _).eqSymm) (.eqRefl _) (le_trans (mul_le_mul_left B (le_of_lt base.andE₂))
      (le_trans (le_succ_self _) (le_fact H)))
  have late : Γ ⊢[PRAAx] le (b*M*one) F :=
    le_congr (by ipra_ring) (.eqRefl _) (le_trans
      (mul_le_mul_left M (le_base_pw (show Γ ⊢[PRAAx] le one (num 25*z.lifts) by ipra_pos [hm])))
      (le_trans fit (le_fact L)))
  have bound := integer_log_le b M B L H one hb hM hB hB late old
  have hZ : Γ ⊢[PRAAx] le one Z := logs.andE₁
  have hJ : Γ ⊢[PRAAx] le (num 100*Z) J := logs.andE₂
  have log : Γ ⊢[PRAAx] le (num 4*Z*A) (num 5*F*J) := by
    change Γ ⊢[PRAAx] le (one*Z*A) (one*F*J+num 3*(F*Z)) at bound
    ipra_le! with [mul_le_mul_left (num 4) bound,mul_le_mul_left F hJ]
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have hx : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le Common.one_le_two _) floor
  have hg : Γ ⊢[PRAAx] le one z.placeCount := by
    change Γ ⊢[PRAAx] le one (totalPlaceCount x*phi s.leftModulus)
    ipra_pos [totient_positive _ srcF.andE₁] using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have floorJ : Γ ⊢[PRAAx] le Z J := le_trans (by ipra_le!) hJ
  have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB (le_trans hZ floorJ)
  have rounding := TerminalGainArchRounding.cofinal s x t B p M L srcF srcG large hB hM win.andE₂ fit
  have paid := costs D f z.placeCount x b Z J F A R ℓ (Common.one_le_mul _ _ hg hx)
    (full_count_eq _ _ srcF.andE₁ six) hZ floorJ scale log rounding
  exact .andI paid.andE₁ (.andI paid.andE₂ (le_congr (.eqRefl _) scale (le_refl _)))

theorem cofinal (s : Inputs) (x t B p M L : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (win : Γ ⊢[PRAAx] window (data s x t B p))
    (fit : let z := data s x t B p
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B p
    let D := denominator s x t B
    let ℓ := level s x t B
    let Z := z.baseLogDen
    let J := z.baseLogNum
    let f := fullCount s.leftModulus x
    let a := x*z.base
    let F := fact L
    let A := logNum M F z.base
    let R := z.far*(z.far*F)+logNum M F p
    Γ ⊢[PRAAx] le (D*f*a*pw A (num 3)) (num 8*ℓ*(F*F*F)) ⋏ le (D*R) (ℓ*F) ⋏
      le (D*z.placeCount*a*(J*J*J)) (ℓ*(Z*Z*Z)) := by
  intro z D ℓ Z J f a F A R
  have h := tight s x t B p M L right srcF srcG large six hB hM win fit
  exact .andI (le_trans h.andE₁ (by ipra_le!)) h.andE₂

#print axioms tight
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeLog
