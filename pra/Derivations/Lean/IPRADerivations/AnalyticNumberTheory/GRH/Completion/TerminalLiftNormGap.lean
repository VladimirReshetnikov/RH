import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMaximalCover

/-! # The principal norm exceeds four times every permitted dimension

The progression modulus is at least X²². The first selected prime is
one modulo that modulus, so it cannot be smaller than the modulus.
The second prime gives the strict inequality for the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank fieldExponent admissible_rank_bounds auxiliaryRank auxiliary_rank_prime)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalNullChoice.Stage (frame_ranks)
open TerminalRateSelected (certified)

variable {n : ℕ}

theorem progression_power {Γ : List (Fm PTm n)} {X q d : PTm n}
    (src : Γ ⊢[PRAAx] source q d) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (pw X (num 22)) (progressionModulus q d X) := by
  let m := nearRank X
  let e := fieldExponent X
  ipra_rcases admissible_rank_bounds X hx as ⟨hm,_,_,_,read⟩
  have square : Γ ⊢[PRAAx] pw (m*m) (num 22) ≐ pw two (e+e) :=
    (pw_mul_bases m m _).eqTrans ((congrMul read.eqSymm read.eqSymm).eqTrans (pw_add two e e).eqSymm)
  have base : Γ ⊢[PRAAx] le two (q*d) :=
    le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul src.andE₁ src.andE₂.andE₁.andE₁)
  have exp : Γ ⊢[PRAAx] le (e+e) (two*(e+num 6)) := by ipra_le!
  exact le_trans (le_congr (.eqRefl _) square (pw_le_pw (num 22) hm))
    (le_trans (pw_le_pw_exp Common.one_le_two exp) (pw_le_pw _ base))

variable {Γ : List (Fm PTm 1)}

theorem selected_first_power (s : Inputs) (X t w J : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (cert : Γ ⊢[PRAAx] certified s X t w J) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (pw X (num 22)) (firstLevelPrime s X t) := by
  let Q := progressionModulus s.leftModulus s.twist X
  let p := firstLevelPrime s X t
  have left := cert.andE₁.andE₂.andE₁
  have hp : Γ ⊢[PRAAx] lt one p := (prime_of_test left.andE₁).andE₁
  have row : Γ ⊢[PRAAx] rem p Q ≐ one := left.andE₂
  have bound : Γ ⊢[PRAAx] le Q p := by
    ipra_rcases lt_or_le p Q as small | ok with [hp,row]
    · have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) small)
      have e := (rem_small pos small).eqSymm.eqTrans row
      exact le_lt_absurd _ (le_congr (.eqRefl _) e (le_refl p)) hp
    exact ok
  exact le_trans (progression_power srcF hx) bound

theorem selected_product_large (s : Inputs) (X t w J : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (cert : Γ ⊢[PRAAx] certified s X t w J) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] lt (pw X (num 22)) (firstLevelPrime s X t * secondLevelPrime s X t) := by
  let p := firstLevelPrime s X t
  let q := secondLevelPrime s X t
  have left := cert.andE₁.andE₂.andE₁
  have hp : Γ ⊢[PRAAx] lt one p := (prime_of_test left.andE₁).andE₁
  have hq : Γ ⊢[PRAAx] lt one q := (prime_of_test cert.andE₁.andE₂.andE₂.andE₁.andE₁).andE₁
  exact lt_of_le_of_lt (selected_first_power s X t w J srcF cert hx)
    (lt_congr (Common.mul_one_right p) (.eqRefl _) (Order.mul_lt_mul_left (le_of_lt hp) hq))

theorem dimension_power {X U f : PTm 1}
    (hx : Γ ⊢[PRAAx] le (num 62501) X) (cap : Γ ⊢[PRAAx] le U (pw X (num 7)))
    (hf : Γ ⊢[PRAAx] le f (pw X (num 12))) :
    Γ ⊢[PRAAx] le (num 4*(U*(two*f))) (pw X (num 22)) := by
  have eight : Γ ⊢[PRAAx] le (num 8) (pw X (num 3)) :=
    le_trans (le_trans (by ipra_le!) hx) (le_base_pw (Common.one_le_succ two))
  exact le_congr (by ipra_ring) (by ipra_pow_eq) (Common.mul_le_mul eight (Common.mul_le_mul cap hf))

theorem selected_norm_gap (s : Inputs) (X t w J U : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w J)
    (cap : Γ ⊢[PRAAx] le U (pw X (num 7))) :
    Γ ⊢[PRAAx] lt (num 4*(U*(two*fullCount (num 18480) X)))
      (firstLevelPrime s X t * secondLevelPrime s X t) := by
  ipra_rcases ordinary_bounds s X t zero orig srcF srcG large (zero_le _) as ⟨hx,_,_,hf,_⟩
  have big := selected_product_large s X t w J srcF cert (le_trans (Common.one_le_succ (num 62500)) hx)
  exact lt_of_le_of_lt (dimension_power hx cap hf) big

/-- Either prime admits a common scalar shift for two matrices of
the full rational dimension of the first block. -/
theorem selected_prime_gap (s : Inputs) (X t w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    let r := auxiliaryRank X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] le (two*(r*(two*f))+num 4) (firstLevelPrime s X t) ⋏
      le (two*(r*(two*f))+num 4) (secondLevelPrime s X t) := by
  intro r f
  ipra_rcases ordinary_bounds s X t zero orig srcF srcG large (zero_le _) as ⟨hx,_,hp,hf,_⟩
  have x1 := le_trans (Common.one_le_succ (num 62500)) hx
  have ranks := frame_ranks X (nearRank X) (le_trans (by ipra_le!) hx) (le_refl _)
  have cap : Γ ⊢[PRAAx] le r (pw X (num 7)) := le_trans (le_add_right _ _) ranks.andE₂.andE₁
  have pos := Common.one_le_mul r f (le_trans Common.one_le_two (auxiliary_rank_prime X x1).andE₁)
    (AnalyticNumberTheory.Order.phi_positive hp)
  have fit : Γ ⊢[PRAAx] le (two*(r*(two*f))+num 4) (num 4*(r*(two*f))) := by ipra_le! with [pos]
  have first := le_trans fit (le_trans (dimension_power hx cap hf)
    (selected_first_power s X t w J srcF cert x1))
  exact .andI first (le_trans first (le_of_lt cert.andE₁.andE₁))

#print axioms selected_prime_gap
#print axioms selected_first_power
#print axioms dimension_power
#print axioms progression_power
#print axioms selected_product_large
#print axioms selected_norm_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
