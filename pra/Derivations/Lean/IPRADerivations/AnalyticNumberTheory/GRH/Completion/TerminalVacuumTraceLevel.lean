import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceDifferent
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterInvolutionColumn

/-! # The finite level filter on the ordinary vacuum series

Fix the two original moduli and the ordinary twist. At any point of
the unmoved series, the mean of the transformed array approximates
the principal-level indicator of the original numerators. All slots
share the same pair of level primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (integralA integralB rawWord levelBit estimate mixedBit)
open SpreadNeighborSplitChart (disc_prime disc_odd)
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open PrincipalLevelSplitRoot (formConstant form_constant_eq)
open SpreadNeighborOrdinaryConductor (conductor)
open SpreadRamifiedIndex (levelTrace level_trace)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd disc_mod_eight)

variable {n : ℕ} {Δ : List (Fm PTm n)}

theorem ordinary_sources :
    Δ ⊢[PRAAx] source (num 18480 : PTm n) (num 9239) ⋏ source one (num 9239) := by
  have p : Δ ⊢[PRAAx] le one (num 18480 : PTm n) := by ipra_le!
  exact .andI (.andI p (.andI disc_prime (.andI disc_odd
      (Gcd.coprime_symm ordinary_twist_class.andE₁))))
    (.andI (le_refl one) (.andI disc_prime (.andI disc_odd (PowerResidue.gcd_one_left _))))

theorem ordinary_constant :
    Δ ⊢[PRAAx] formConstant (num 9239 : PTm n) ≐ num 2310 :=
  Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two))
    ((form_constant_eq _ disc_mod_eight).eqSymm.eqTrans (by ipra_ring))

theorem ordinary_progression :
    Δ ⊢[PRAAx] dvd (num 18480 : PTm n) (two*(num 9239+one)) :=
  dvd_of_multiple (k := one) (by ipra_ring)

def ordinaryInputs (S : Inputs) : Inputs :=
  { S with leftModulus := num 18480, rightModulus := one, twist := num 9239 }

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t x : PTm 1)

def levelThreshold := cutoffWithSupply supplyThreshold (ordinaryInputs S) t

theorem array_level (f g : ZB) (L r v y j : PTm 1) (hx : Γ ⊢[PRAAx] le (levelThreshold S t) x) :
    Γ ⊢[PRAAx] levelTrace (ordinaryInputs S) x t f g L (num 2310) r v y j :=
  level_trace _ _ _ _ _ _ _ _ _ _ _ rfl ordinary_sources hx ordinary_progression ordinary_constant

def filteredPoint (L r v y s i j : PTm 1) :=
  let U := ordinaryInputs S
  let Q := progressionModulus U.leftModulus U.twist x
  let b := cofinalBase U x t
  let W := windowWidth U x t
  let M := principalProduct U.twist Q b W
  let π := piM U.twist Q b W
  let T := num 2310
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let P := conductor r v
  let l := r+v+num 3
  let z := point L P y l s i
  let u := levelBit integralA integralB L T P (M*M) z η
  occupied L P y l s i ⟶
    Fm.iff (le one (mixedBit integralA integralB L T P (M*M) z η)) (le one u) ⋏
      estimate integralA integralB L T P (M*M) z j u η

theorem filtered_point (L r v y s i j : PTm 1) (hx : Γ ⊢[PRAAx] le (levelThreshold S t) x) :
    Γ ⊢[PRAAx] filteredPoint S t x L r v y s i j := by
  let P := conductor r v
  let l := r+v+num 3
  let z := point L P y l s i
  have hp := conductor_positive (Γ := Γ) r v
  have a := point_of_iff L P y l s i hp (conductor_dvd r v)
    (different_member_iff rawWord integralA integralB L P l z hp)
  have b := array_level S t x integralA integralB L r v z j hx
  refine .impI ?_
  ipra_branch h
  have e := (a.wk.impE h).andE₂
  exact .andI (b.wk.andE₁.iffTrans
    (.iffI (.impI Prf.hyp0.andE₂) (.impI (.andI e.wk Prf.hyp0)))) (b.wk.andE₂.andE₂.impE e)

/-- Choosing the threshold itself leaves only the occupied-address guard. -/
theorem filtered_point_closed (L r v y s i j : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (filteredPoint S t (levelThreshold S t) L r v y s i j) :=
  closeUniv 1 (filtered_point S t _ L r v y s i j (le_refl _))

#print axioms ordinary_sources
#print axioms ordinary_constant
#print axioms ordinary_progression
#print axioms array_level
#print axioms filtered_point
#print axioms filtered_point_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
