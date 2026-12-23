import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePooledSize

/-! # Pooled local fees at the ordinary cutoff

Read the empty-row factor at the actual place count of the source.
The near cutoff bounds its binary length, and the far cutoff pays
for the weighted fee of each lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (subst_total)
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)}

theorem pooled_geometry (s : Inputs) (x t B p v q₁ q₂ : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hq₂ : Γ ⊢[PRAAx] le two q₂)
    (win₁ : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s x t) (num 11)))
    (win₂ : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s x t) (num 11)))
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let z := data s x t B p
    let m := z.lifts
    let k := z.rank
    let f := z.placeCount
    let r := auxiliaryRank x
    let G := flatFactor q₁ q₂ r f zero
    Γ ⊢[PRAAx] le one G ⋏ le G (pw two (pw x (num 34))) ⋏
      le (two*pooledZ m r v*pooledA r f*pw x (num 34)+two*pooledC m r k v) (v*z.far) ⋏
      le one m := by
  intro z m k f r G
  have read : Γ ⊢[PRAAx] fullCount s.leftModulus x ≐ f := full_count_eq _ _ srcF.andE₁ six
  have eq : Γ ⊢[PRAAx] flatFactor q₁ q₂ r (fullCount s.leftModulus x) zero ≐ G := by
    unfold G flatFactor
    ipra_rw [read] using [subst_total,pw,subst_ap2]
  have fit := flat_fits s x t q₁ q₂ zero srcF srcG large hq₁ hq₂ win₁ win₂ (zero_le _)
  refine .andI (le_congr (.eqRefl _) eq fit.andE₁)
    (.andI (le_congr eq (.eqRefl _) fit.andE₂) (.andI ?_ (pw_one_le Common.one_le_two _)))
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have hx : Γ ⊢[PRAAx] le (num 2673) x := le_trans (le_trans (by ipra_le!) ha)
    (le_trans (le_base_pw (Common.one_le_succ _)) ax)
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx₄,hr,square,hk,_⟩
  have hm := Common.le_of_sq_le (le_trans square (mul_le_mul_right x hx₄))
  have hf := le_congr read (.eqRefl _) (full_count_twelfth s x t srcF large)
  have sep := fixed_scale_separation s x t B srcF srcG large hB
  have far : Γ ⊢[PRAAx] le (pw x (num 59)) z.far :=
    le_trans (pw_le_pw_exp sep.andE₁ (by ipra_le!)) sep.andE₂.andE₁
  exact le_trans (pooled_size x m r k f v hx hm hr hk hf) (mul_le_mul_left v far)

#print axioms pooled_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
