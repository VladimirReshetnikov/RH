import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassCofinal

/-! A logarithmic exponent suffices for all twice-the-place-count slots. At every lifting rank there is room for the squared Gauss bound and the cost of grouping by conductors. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor_power)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open SpreadBesselScale (sourceRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (x : PTm n) := x*num 48+one
def exponent (x : PTm n) := degree x+two

ipra_subst degree
ipra_subst exponent

theorem budget (q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (modulus : Γ ⊢[PRAAx] le q x)
    (hx : Γ ⊢[PRAAx] le (num 243) x) :
    Γ ⊢[PRAAx] le (two*fullCount q x*pw two x*pw two x) (pw two (degree x)) := by
  have radius := conductor_power q x hq modulus hx
  have phi := SieveWeightFacts.phi_le (Common.pos_of_one_le radius.andE₁)
  have cap := le_trans (le_trans phi radius.andE₂) (pw_le_pw (num 46) (amplitude_absorb x))
  refine le_congr (.eqRefl _) ?_
    (mul_le_mul_right (pw two x) (mul_le_mul_right (pw two x) (mul_le_mul_left two cap)))
  unfold degree
  ipra_pow_eq

theorem rank_room (x i : PTm n) (hx : Γ ⊢[PRAAx] le (num 32) x)
    (hi : Γ ⊢[PRAAx] le (sourceRank x) i) :
    Γ ⊢[PRAAx] le (two*(succ (exponent x))) (succ i) := by
  have wide := (SpreadBesselScale.ranks x hx).andE₂.andE₂.andE₁
  have sq := (admissible_rank_bounds x (le_trans (Common.one_le_succ (num 31)) hx)).andE₁
  unfold SpreadLinkRatio.wide at wide
  unfold exponent degree
  ipra_le! with [wide,sq,hx,hi]

theorem ordinary (q x h L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (modulus : Γ ⊢[PRAAx] le q x)
    (hx : Γ ⊢[PRAAx] le (num 243) x) :
    let F := two*fullCount q x
    let T := pw two x
    Γ ⊢[PRAAx] le one (principal F (degree x) h L) ⋏
      le (T*total F (degree x) h L) (succ T*principal F (degree x) h L) :=
  bound _ _ _ _ _ (pw_one_le Common.one_le_two x) (budget q x hq modulus hx)

#print axioms budget
#print axioms rank_room
#print axioms ordinary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta
