import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelLogTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel

/-! Evaluate the two-weight logarithmic target at the original
cofinal rank, field and weight base. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalLog

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_of_eq' dvd_trans')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds nearRank)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff field_count_fits)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open FinalLevelPlaceCount (cofinal_count_bounds fullCount)
open FinalLevelLogTarget (meanNumerator mean_le targetNumerator target_range)

variable {Γ : List (Fm PTm 1)}

def baseLog (s : Inputs) (x t M : PTm 1) : PTm 1 :=
  logNumerator M (conductor s.leftModulus x) (farCutoff s x t)

def weightLogSum (s : Inputs) (x t M : PTm 1) : PTm 1 :=
  let N := farCutoff s x t
  meanNumerator (length (fixedPlaces s x t)) (fullCount s.leftModulus x)
    M (logDenominator M N) x N (cofinalBase s x t)

private theorem rank_two (x : PTm 1) (hx : Γ ⊢[PRAAx] le two x) :
    Γ ⊢[PRAAx] le two (nearRank x) := by
  let m := nearRank x
  have square := le_trans hx (admissible_rank_bounds x (le_trans Common.one_le_two hx)).andE₁
  refine .orE (lt_or_le one m) Prf.hyp0 ?_
  let Δ := le m one :: Γ
  have small : Δ ⊢[PRAAx] le (m*m) one :=
    le_congr (.eqRefl _) (Common.mul_one_right one) (Common.mul_le_mul Prf.hyp0 Prf.hyp0)
  exact le_lt_absurd _ small square.wk

/-- Both the original conductor including the twist and the exact
two-weight logarithm fit at the computed cofinal base. -/
theorem cofinal_weight_guards (s : Inputs) (x t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus) :
    let b := cofinalBase s x t
    let q := conductor s.leftModulus x
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le two (nearRank x) ⋏ le one f ⋏ le (q*s.twist) b ⋏
      le (weightLogSum s x t M) (f*baseLog s x t M) ⋏
      le (length (fixedPlaces s x t)) f ⋏ le one (offWeight x (farCutoff s x t) b) ⋏
      le (offWeight x (farCutoff s x t) b) b := by
  intro b q f
  let a := (atNear s x t).geometry.scale
  let N := farCutoff s x t
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  have largePlaces : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) largePlaces
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t largePlaces)
  have scales := selected_scale_separation s x t u c a one srcF srcG baseLarge ratio.andE₁
    (le_refl a) ratio.andE₂ (le_refl one)
  have hxN : Γ ⊢[PRAAx] le x N :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) scales.andE₂.andE₁
  have hb := le_trans (Common.one_le_succ (num 4)) scales.andE₂.andE₂.andE₂.andE₁
  have hq := (PrimeRemainderAdmissibleConductor.selected_conductor s x t u c a srcF srcG baseLarge
    ratio.andE₁ (le_refl a) ratio.andE₂).andE₁
  have div : Γ ⊢[PRAAx] dvd (q*N) b := scales.andE₂.andE₂.andE₂.andE₂.andE₁
  have weight := split_weight_bounds q x N b hq scales.andE₁ hxN hb div
  have sixPos : Γ ⊢[PRAAx] num 6 ≐ succ (pred (num 6)) := Common.succ_pos (num 5)
  have basePos : Γ ⊢[PRAAx] num 18480 ≐ succ (pred (num 18480)) := Common.succ_pos (num 18479)
  have six := dvd_trans' sixPos basePos
    (dvd_of_eq' sixPos (show Γ ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring)) orig
  have count := cofinal_count_bounds s x t largePlaces srcF.andE₁ six
  have kPos : Γ ⊢[PRAAx] le one (nearExponent t) :=
    le_trans (Common.one_le_succ (num 62500)) (le_add_right _ _)
  have aX : Γ ⊢[PRAAx] le a x := le_trans (le_base_pw kPos) (cofinal_guards s x t baseLarge).andE₁.andE₁
  have dN : Γ ⊢[PRAAx] le s.twist N := le_trans (le_add_right _ _)
    (le_trans (field_count_fits s x t large) (le_trans aX hxN))
  have qb := dvd_le' (Common.pos_of_one_le (Common.one_le_mul q N hq (le_trans scales.andE₁ hxN)))
    div (Common.pos_of_one_le hb)
  have dTwo : Γ ⊢[PRAAx] le two s.twist := srcF.andE₂.andE₁.andE₁
  have mx := rank_two x (le_trans dTwo (le_trans (le_add_right _ _) (le_trans (field_count_fits s x t large) aX)))
  have wLo := weight.andE₂.andE₂.andE₁
  have wHi := weight.andE₂.andE₂.andE₂.andE₁
  have mean := mean_le u f M (logDenominator M N) x N b count.andE₂ hb wHi
  exact .andI mx (.andI count.andE₁ (.andI (le_trans (mul_le_mul_left q dN) qb)
    (.andI mean (.andI count.andE₂ (.andI wLo wHi)))))

/-- Use the exact cofinal weights in the original final-level target,
given the scaled discriminant logarithm at the same resolution. -/
theorem cofinal_target_range (s : Inputs) (x t M C : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (scaled : Γ ⊢[PRAAx] le (num 19*baseLog s x t M) C ⋏ le C (num 23*baseLog s x t M)) :
    let f := fullCount s.leftModulus x
    let m := nearRank x
    let L := baseLog s x t M
    let T := targetNumerator m f L (weightLogSum s x t M) C
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*f*(m*L))) T ⋏ zle T (ZT.ofNat (two*f*(num 24*m*L))) := by
  have guards := cofinal_weight_guards s x t M srcF srcG large orig
  exact target_range _ _ _ _ _ guards.andE₁ guards.andE₂.andE₂.andE₂.andE₁ scaled.andE₁ scaled.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalLog
