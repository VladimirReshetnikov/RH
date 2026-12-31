import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelLift

/-! # The full trace array at the selected principal level

The progression condition implies 2310 divides T = (d+1)/4, so the
conductor exponent from the ordinary vacuum still suffices. This
specializes the transformed column and its single Fourier mean at
the same selected primes, allowing any number of slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox (LevelData meanLaw level_mean)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM order_data)
open PrincipalLevelSplitRoot (formConstant form_constant_eq)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)

variable {n : ℕ} {Δ : List (Fm PTm n)}

theorem twist_conductor (d T r v : PTm n)
    (div : Δ ⊢[PRAAx] dvd (num 18480) (two*(d+one)))
    (read : Δ ⊢[PRAAx] d+one ≐ (two*two)*T) :
    Δ ⊢[PRAAx] dvd (conductor r v) (pw T (r+v+num 3)) := by
  let q := quo (two*(d+one)) (num 18480)
  have h : Δ ⊢[PRAAx] two*(two*(two*T)) ≐ two*(two*(two*(num 2310*q))) := by
    exact (congrMul (.eqRefl two) ((mul_assoc two two T).eqSymm.eqTrans read.eqSymm)).eqTrans
      ((factor_of_dvd div).eqTrans (by ipra_ring))
  have g := dvd_of_multiple (Common.two_mul_cancel (Common.two_mul_cancel (Common.two_mul_cancel h)))
  exact dvd_trans_all (conductor_dvd r v) (Common.pw_dvd_of_dvd _ g)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def levelTrace (f g : ZB) (L T r v y j : PTm 1) :=
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  meanLaw f g L T (conductor r v) (principalProduct d Q b W) (r+v+num 3) y j (piM d Q b W)

/-- Supply the selected generator's Bézout coefficients, the inverse of the
discriminant modulo its norm and the conductor conditions to any derivation. -/
theorem level_data (T r v : PTm 1) (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (eq : Γ ⊢[PRAAx] formConstant s.twist ≐ T) :
    let d := s.twist
    let Q := progressionModulus s.leftModulus d x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    LevelData Γ T (conductor r v) (principalProduct d Q b W) (r+v+num 3) (piM d Q b W) := by
  have a := level_inputs s x t left src large div
  have h := order_data _ _ _ _ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂
  have read := (form_constant_eq s.twist a.andE₂.andE₂).eqTrans (congrMul (.eqRefl _) eq)
  have ht := twist_conductor s.twist T r v (by rwa [← left]) read
  dsimp only at h
  ipra_obtain ⟨hp,hq,hlt,hm,cop,hc,_,hn⟩ := h
  have disc : Γ ⊢[PRAAx] ZT.eq (TraceForm.disc (-ZT.ofNat T) (ZT.ofNat one)) (-ZT.ofNat s.twist) := by
    ipra_lc [TraceForm.disc] natEq read
  exact ⟨conductor_positive r v, hm, QuadraticPrincipalIdeal.replace_constant _ _ _ _ eq hn,
    ⟨_, _, QuadraticCoprime.bezout _ _ _ _ _ hp hq hlt hn⟩,
    ⟨_, _, QuadraticCoprime.inverse_negative _ _ _ disc hc⟩, conductor_coprime s x r v _ left cop, ht⟩

theorem level_trace (f g : ZB) (L T r v y j : PTm 1) (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (eq : Γ ⊢[PRAAx] formConstant s.twist ≐ T) :
    Γ ⊢[PRAAx] levelTrace s x t f g L T r v y j :=
  level_mean f g L T _ _ _ y j _ (level_data s x t T r v left src large div eq)

#print axioms twist_conductor
#print axioms level_data
#print axioms level_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
