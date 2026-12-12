import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchBranchReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount

/-! The residual term in the branch allowance covers the extra
projection and class factor x^99 in the translated form estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectionAllowance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open private log_lower from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

open FinalLevelPlaceCount (fullCount full_count_eq)

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (fit : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B P
    let A := logNum M (fact L) z.base
    let a := x*z.base
    let F := fact L
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le (F*pw x (num 99)) (num 32*f*a*A) := by
  intro z A a F f
  let m := z.lifts
  let u := length z.places
  let c := totalPlaceCount x
  let W := (atNear s x t).geometry.scale
  let N := z.far
  let b := z.base
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c W B srcF srcG baseLarge ratio.andE₁ (le_refl W) ratio.andE₂ hB
  have hx := scales.andE₁
  have hm : Δ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have near := scales.andE₂.andE₁
  have far := scales.andE₂.andE₂.andE₁
  have Nb : Δ ⊢[PRAAx] le N b := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have x99 : Δ ⊢[PRAAx] le (pw x (num 99)) b :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans near Nb)
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have wide : Δ ⊢[PRAAx] le (pw two (num 34)) b :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (show Δ ⊢[PRAAx] le (num 34) (num 62501) by ipra_le!)
        (le_trans cfd.andE₁ (le_base_pw Common.one_le_two))))
      (le_trans cfd.andE₂.andE₂.andE₂.andE₁ Nb)
  have hLen : Δ ⊢[PRAAx] le (M*b) F :=
    le_trans (mul_le_mul_left M (le_base_pw (show Δ ⊢[PRAAx] le one (num 25*m) by ipra_pos [hm])))
      (le_trans fit (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have logs := log_lower M F b hM wide hLen
  have hφ := totient_positive s.leftModulus srcF.andE₁
  have hf : Δ ⊢[PRAAx] le one f := by
    ipra_rw [full_count_eq _ _ srcF.andE₁ six]
    change Δ ⊢[PRAAx] le one (c*phi s.leftModulus)
    ipra_pos [hφ] using [c,totalPlaceCount,coefficient,l0]
  have unit : Δ ⊢[PRAAx] le one (num 32*f*x) := by ipra_pos [hx,hf]
  have hA : Δ ⊢[PRAAx] le F A := le_trans (by ipra_le!) logs
  dsimp only [a]
  exact le_congr (one_mul _) (by ipra_ring) (Common.mul_le_mul unit
    (Common.mul_le_mul hA (show Δ ⊢[PRAAx] le (pw x (num 99)) z.base from x99)))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectionAllowance
