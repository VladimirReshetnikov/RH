import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes

/-! # The finite Fourier test with the selected prime supply

Use the norm witness at the same pair as the two level primes. The
caller provides the prime-supply hypotheses and arbitrary integral
coordinate programs. No separate norm or inverse witnesses are inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelModulus (progressionModulus progression_guards twist_residue)
open PrincipalLevelComputedNorm (normData)
open PrincipalLevelOrder (projection selected_projection)
open SelectedLevelFinalPrime (sixteen_of_orig)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def levelProjection (f g r v : ZB) (N y z j : PTm 1) :=
  projection f g r v s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t) N y z j

theorem level_inputs (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    let Q := progressionModulus s.leftModulus s.twist x
    Γ ⊢[PRAAx] normData s.twist Q (cofinalBase s x t) (windowWidth s x t) ⋏
      dvd ((two*two)*s.twist) Q ⋏ rem s.twist (num 8) ≐ num 7 := by
  have u := src.andE₁.andE₁
  have v' := le_trans Common.one_le_two src.andE₁.andE₂.andE₁.andE₁
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have sixteen := sixteen_of_orig _ orig
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus :=
    dvd_trans_all (dvd_of_multiple
      (show Γ ⊢[PRAAx] num 16 ≐ (two*two)*(two*two) by ipra_ring)) sixteen
  have guard := progression_guards _ _ x u v' four
  have pair := level_primes s x t left src large div
  exact .andI pair.andE₂.andE₂ (.andI guard.andE₂ (twist_residue _ _ u sixteen div))

theorem level_projection (f g r v : ZB) (N y z j : PTm 1) (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] levelProjection s x t f g r v N y z j := by
  have a := level_inputs s x t left src large div
  exact selected_projection f g r v _ _ _ _ N y z j a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂

theorem level_projection_closed (f g r v : ZB) (N y z j : PTm 1) (left : s.leftModulus = num 18480) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      ((source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ⋏
        le (cutoffWithSupply supplyThreshold s t) x ⋏ dvd s.leftModulus (two*(s.twist+one)) ⟶
          levelProjection s x t f g r v N y z j) :=
  closeUniv 1 (.impI (level_projection s x t f g r v N y z j left
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

#print axioms level_inputs
#print axioms level_projection
#print axioms level_projection_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
