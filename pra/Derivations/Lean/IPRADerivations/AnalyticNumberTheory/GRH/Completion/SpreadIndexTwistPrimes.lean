import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # Use the principal norm pair for both level tests

Read the two entries at the collision selected by the class count.
The prime supply theorem gives the individual bounds as well as the
norm identity for their product. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open Primes (prime)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply cofinal_all_available_of_tower)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrimeWindowTowerFinalSupply (tower_supply principal_norm_above_cutoff)
open PrincipalLevelComputedNorm (normData)
open PrincipalLevelModulus (progressionModulus)
open SelectedLevelFinalPrime (sixteen_of_orig)
open SpreadLinkFilling (interval)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def firstLevelPrime :=
  SpreadLinkPrincipal.first s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)

def secondLevelPrime :=
  SpreadLinkPrincipal.second s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)

theorem level_primes (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    let q := firstLevelPrime s x t
    let p := secondLevelPrime s x t
    let b := cofinalBase s x t
    Γ ⊢[PRAAx] (prime q ⋏ prime p) ⋏ (interval b q ⋏ interval b p) ⋏
      normData s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t) := by
  intro q p b
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have small : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have sixteen := sixteen_of_orig _ orig
  have supply := cofinal_all_available_of_tower supplyThreshold tower_supply s x t
    src.andE₁ src.andE₂ small sixteen div (le_trans (le_add_left _ _) large)
  have pair := SpreadLinkPrincipal.cofinal s x t src.andE₁ src.andE₂ small sixteen div supply
  exact .andI pair.andE₁ (.andI pair.andE₂
    (principal_norm_above_cutoff s x t src.andE₁ src.andE₂ large sixteen div))

#print axioms level_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
