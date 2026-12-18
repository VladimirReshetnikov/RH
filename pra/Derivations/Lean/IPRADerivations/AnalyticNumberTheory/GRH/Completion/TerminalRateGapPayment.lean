import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateComplement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleHarmonic

/-! # Cost of the complementary jet gap

The product of the two ranks is already below the far cutoff. Thus the
direction gap costs at most one far cutoff times the base per missing
column, well within the allowance for completing the auxiliary forms. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateGapPayment

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds full_count_eq)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost rankFactor)
open TerminalRateAccount (schedule demand)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {Γ : List (Fm PTm 1)}

theorem ranks (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    Γ ⊢[PRAAx] le one x ⋏ le one o.far ⋏ le (o.lifts*o.rank) o.far ⋏
      le (offWeight x o.far o.base) o.base := by
  intro o
  let a := (atNear s x t).geometry.scale
  let u := length o.places
  let c := totalPlaceCount x
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have far := selected_scale_separation s x t u c a B srcF srcG floor ratio.andE₁ (le_refl a)
    ratio.andE₂ hB
  have hx := far.andE₁
  have hN : Γ ⊢[PRAAx] le (pw x (num 7)) o.far :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) far.andE₂.andE₁
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx4,hr,hm,hk,_,hw,_,_⟩
  have lift := (size x o.lifts (auxiliaryRank x) o.rank hx4 hr hm hk).andE₁
  have k₆ : Γ ⊢[PRAAx] le o.rank (pw x (num 6)) := by
    have h := mul_le_mul_left (pw x (num 5)) hx4
    have up : Γ ⊢[PRAAx] le (succ (auxiliaryRank x)) (pw x (num 5)*x) := by
      ipra_le! with [hr,pw_one_le hx (num 5),h]
    exact le_trans hk (le_congr (.eqRefl _) (pw_succ x (num 5)).eqSymm up)
  have prod := le_congr (mul_comm _ _) (pw_succ x (num 6)).eqSymm (Common.mul_le_mul k₆ lift)
  exact .andI hx (.andI (le_trans (pw_one_le hx _) hN) (.andI (le_trans prod hN) hw))

private theorem pay (K S E F N x b f u w m k G ℓ Δ r v : PTm 1)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le one N)
    (mk : Γ ⊢[PRAAx] le (m*k) N) (hw : Γ ⊢[PRAAx] le w b)
    (hu : Γ ⊢[PRAAx] le u f)
    (gap : Γ ⊢[PRAAx] le Δ (num 30*(S*E*(u*b+monus f u*w)*G)))
    (log : Γ ⊢[PRAAx] le G (b*F))
    (paid : Γ ⊢[PRAAx] le (K*(num 100*f*(x*b))) ℓ) :
    Γ ⊢[PRAAx] le (K*monus v r*m*k*Δ) (S*E*F*completionCost N b ℓ r v) := by
  have weight : Γ ⊢[PRAAx] le (u*b+monus f u*w) (f*b) := by
    ipra_le! with [mul_le_mul_left (monus f u) hw,congrMul (eq_add_of_le hu) (.eqRefl b)]
  have reserve : Γ ⊢[PRAAx] le (K*(num 30*(f*b))) ℓ := by
    ipra_le! with [mul_le_mul_left (K*(num 100*f*b)) hx,paid]
  have first := le_trans gap
    (mul_le_mul_left (num 30) (Common.mul_le_mul (mul_le_mul_left (S*E) weight) log))
  have middle := mul_le_mul_left (K*monus v r) (Common.mul_le_mul mk first)
  have last := mul_le_mul_left (S*E*F*N*b*monus v r) reserve
  have room := mul_le_mul_left (S*E*F*N*b*monus v r*ℓ) hN
  ipra_le! with [middle,last,room] using [completionCost,rankFactor]

theorem cofinal (s : Inputs) (x t B D M L r v : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let o := data s x t B p
    let E := levelPower (fullCount s.leftModulus x)
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    Γ ⊢[PRAAx] le (K*monus v r*o.lifts*o.rank*amount s x t B D M L)
      (fact o.far*E*fact L*completionCost o.far o.base ℓ r v) := by
  intro p o E K ℓ
  let f := fullCount s.leftModulus x
  let u := length o.places
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have hq := sources.andE₁.andE₁
  have count := cofinal_count_bounds s x t places hq six
  have eq : Γ ⊢[PRAAx] f ≐ o.placeCount := full_count_eq _ _ hq six
  have sz := ranks s x t B p sources.andE₁ sources.andE₂ places hB
  have gap := TerminalRateDirection.at_discriminant s x t B D M L left sources.andE₁ sources.andE₂
    large div hB bounds mesh horizon
  have reserve := TerminalRateColumnReserve.cofinal s x t B p right sources.andE₁ sources.andE₂ places hB
  have paid : Γ ⊢[PRAAx] le (K*(num 100*f*(x*o.base))) ℓ :=
    le_congr (congrMul (.eqRefl K) (congrMul (congrMul (.eqRefl _) eq.eqSymm) (.eqRefl _)))
      (.eqRefl _) reserve
  exact pay K (fact o.far) E (fact L) o.far x o.base f u (offWeight x o.far o.base) o.lifts o.rank
    (logNum M (fact L) o.base) ℓ (amount s x t B D M L) r v sz.andE₁ sz.andE₂.andE₁
    sz.andE₂.andE₂.andE₁ sz.andE₂.andE₂.andE₂ count.andE₂ gap.andE₂.andE₂
    (DecayScheduleHarmonic.log_num_le_cutoff M (fact L) o.base o.base (amplitude_absorb o.base)) paid

theorem scheduled (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let a := schedule s x t B p D r z
    let E := levelPower (fullCount s.leftModulus x)
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    Γ ⊢[PRAAx] le (K*monus v r*o.lifts*o.rank*amount s x t B D a.mesh a.horizon)
      (fact o.far*E*fact a.horizon*completionCost o.far o.base ℓ r v) := by
  intro x p o a E K ℓ
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K))
    (z.extent o) sources.andE₁ sources.andE₂ places
  exact cofinal s x t B D a.mesh a.horizon r v left right sources large div hB bounds
    clock.andE₁ clock.andE₂.andE₁

#print axioms ranks
#print axioms cofinal
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateGapPayment
