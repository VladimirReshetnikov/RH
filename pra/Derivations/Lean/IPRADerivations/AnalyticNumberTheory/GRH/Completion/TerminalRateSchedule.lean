import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchSharedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchFiniteLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalHeight

/-! One mesh and horizon for the corrected determinant, the signed
gain and the full finite-prime loss. The extra mesh allowance includes
the corrected action. The horizon covers its entire support. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 6300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateSchedule

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalCorrectedHeight (Price)
open TerminalGainArchActualPrice (horizonDemand meshFloor)
open TerminalGainArchSharedClock (meshAt horizonAt horizonFloorAt)
open TerminalGainCofinalSource (data ready cofinal_ready)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainScalarSigned (denominator gain)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor count lossBound levelBudget source_cost)
open TerminalSourceMeshPrice (value)

variable {Γ : List (Fm PTm 1)}

def window (s : SourceData) :=
  le s.far s.exceptionPrime ⋏ le s.exceptionPrime (pw s.base (num 25*s.lifts))

def loss (s : SourceData) (M L : PTm 1) :=
  le (factor s*ap2 (sumF (s.lossCost M (fact L))) (count s) (var 0)) (lossBound s (fact L))

private theorem rank (S : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) :
    Γ ⊢[PRAAx] le two (nearRank x) ⋏ le (num 8) x := by
  have floor : Γ ⊢[PRAAx] le (cutoffFloor S t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards S x t floor as ⟨_,_,_,_,hp,ha,_⟩
  have hx : Γ ⊢[PRAAx] le (num 8) x := le_trans (le_trans (by ipra_le!) ha)
    (le_trans (le_base_pw (Common.one_le_succ (num 2499))) hp)
  let m := nearRank x
  have sq := (admissible_rank_bounds x (le_trans (Common.one_le_succ (num 7)) hx)).andE₁
  have low : Γ ⊢[PRAAx] le two (m*m) := le_trans (le_trans (by ipra_le!) hx) sq
  refine .andI (.orE (lt_or_le one m) Prf.hyp0 ?_) hx
  have small : le m one :: Γ ⊢[PRAAx] le (m*m) one := by
    ipra_le! with [(Prf.hyp0 : le m one :: Γ ⊢[PRAAx] le m one)]
  exact le_lt_absurd _ small low.wk

theorem loss_at (S : Inputs) (x t B P I M L : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data S x t B P)) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*horizonDemand S x t I) L) :
    Γ ⊢[PRAAx] loss (data S x t B P) M L := by
  let s := data S x t B P
  have h := cofinal_cutoff_bounds S x t sources.andE₁ sources.andE₂ large
  have bound := rank S x t large
  have hN : Γ ⊢[PRAAx] le (num 8) s.far := le_trans
    (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (le_trans (le_trans (by ipra_le!) h.andE₁) (le_base_pw Common.one_le_two))))
    h.andE₂.andE₂.andE₂.andE₁
  have range : Γ ⊢[PRAAx] le (M*pw s.base (num 25*s.lifts)) L :=
    le_trans (mul_le_mul_left M (le_trans (le_add_left _ _) (le_add_right _ _))) hL
  have cap := TerminalGainArchFiniteLevel.cofinal S x t B P M L sources.andE₁ sources.andE₂
    large hB hM hp.andE₂ range
  have level : Γ ⊢[PRAAx] levelBudget s M (fact L) :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) cap
  exact source_cost s B s.conductor M (fact L) rfl rfl bound.andE₁ hN hp.andE₁ hB
    h.andE₂.andE₁ h.andE₂.andE₂.andE₁ level

def price (S : Inputs) (x t B P I A N : PTm 1) : Price :=
  let M := meshAt S x t (succ A)
  let L := horizonAt S x t I (succ A) N
  let V := rate (data S x t B P).far
  ⟨M,L,denominator S x t B P V,gain S x t B P M L V⟩

def funded (s : SourceData) (A N : PTm 1) (p : Price) :=
  le one p.mesh ⋏ le (p.mesh*N) p.horizon ⋏ le A p.mesh ⋏ le one p.divisor ⋏
    loss s p.mesh p.horizon ⋏
    zle p.gain (ZT.ofNat p.divisor*ZT.ofNat (value s p.mesh p.horizon))

theorem scheduled (S : Inputs) (x t B P I A N : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data S x t B P)) :
    Γ ⊢[PRAAx] funded (data S x t B P) A N (price S x t B P I A N) := by
  have three : Γ ⊢[PRAAx] le (num 3) S.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) S.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) S.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have guards := cofinal_ready S x t B P sources.andE₁ sources.andE₂ large hB three four six
  have c := TerminalGainArchSharedClock.paid S x t I (succ A) N sources.andE₁ sources.andE₂ large
  have pay := TerminalGainScalarChosenGain.at_floors S x t B P (meshFloor S x t+succ A)
    (horizonFloorAt S x t I (succ A) N) right sources.andE₁ sources.andE₂ large hB guards
  have hM := le_trans (Common.one_le_succ A) c.andE₂.andE₂.andE₁
  have hA := le_trans (le_succ_self A) c.andE₂.andE₂.andE₁
  have fees := loss_at S x t B P I _ _ sources large hB hp hM c.andE₂.andE₁
  exact .andI hM (.andI c.andE₂.andE₂.andE₂ (.andI hA (.andI pay.andE₂.andE₂.andE₁
    (.andI fees pay.andE₂.andE₂.andE₂.andE₁))))

#print axioms loss_at
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateSchedule
