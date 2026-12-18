import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCancellation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValueReadings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormSchedule

/-! # Compute the empty-row multiplier and its common logarithmic term

Write A/B for the empty squared norm and C/D for the main one. A
positive H clearing the empty value gives the multiplier HA·D/(B·C).
Its denominator may be much larger than the prime range. The factorial
test controls the support after cancellation. All comparisons here
involve only finite arithmetic on the two fractions and their readings.
-/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open PhiLower (prime_two)
open Products (fact)
open RationalLogarithmRate (harmonicCeiling split_ceiling)
open RationalSupMetric (denominatorOf)
open RationalValueClearing (fraction fraction_cross fraction_value)
open SignedPrimeHeight (Scale atIndex floorReadings priced_ratio)

variable {Γ : List (Fm PTm 1)}

def normTest (A B C D T f J R : PTm 1) :=
  le one A ⋏ le one B ⋏ le one C ⋏ le one D ⋏
    zle (harmonicCeiling A B T R+harmonicCeiling D C T R+ZT.ofNat J)
      (ZT.ofNat (num 8*f*T))

theorem norm_comparison {H A B C D T f X J R : PTm 1}
    (ht : Γ ⊢[PRAAx] le one T) (hr : Γ ⊢[PRAAx] le one R)
    (hh : Γ ⊢[PRAAx] le one H) (small : Γ ⊢[PRAAx] le H (pw two X))
    (tests : Γ ⊢[PRAAx] normTest A B C D T f J R) :
    let q := fraction (H*A*D) (B*C)
    Γ ⊢[PRAAx] normComparison q A B C D T X f J
      (harmonicCeiling A B T R-ZT.ofNat (num 4*f*T)) := by
  intro q
  unfold normTest at tests
  ipra_rcases tests as ⟨ha,hb,hc,hd,fee⟩
  have u := Common.one_le_mul _ _ (Common.one_le_mul _ _ hh ha) hd
  have v := Common.one_le_mul _ _ hb hc
  have cross := fraction_cross (H*A*D) v
  have price := split_ceiling (a := ZT.ofNat (num 4*f*T))
    (b := ZT.ofNat (num 4*f*T)-ZT.ofNat J) ht hr ha hb hc hd (by ipra_zle zsl fee)
  refine .andI (fraction_value prime_two u v).andE₁ (.andI ?_ price)
  exact le_congr cross.eqSymm (.eqRefl _) (mul_le_mul_left (denominatorOf q)
    (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (mul_le_mul_right (A*D) small)))

def NormInput.calibrated (p : NormInput) (s : Scale) (f H R : PTm 1) : NormInput :=
  let T := s.index.index.U*s.index.index.F
  {p with
    multiplier := fraction (H*p.emptyNum*p.mainDen) (p.emptyDen*p.mainNum)
    common := harmonicCeiling p.emptyNum p.emptyDen T R-ZT.ofNat (num 4*atIndex (atIndex f)*T)}

def NormInput.size (p : NormInput) (H : PTm 1) :=
  H*p.emptyNum*p.mainDen*(p.emptyDen*p.mainNum)

def NormInput.readings (p : NormInput) (s : Scale) (u f b w r X Y M L V E H R m k : PTm 1) :=
  let idx := fun t => atIndex (atIndex t)
  let j := succ (fstT (sndT (var 0 : PTm 1)))
  let z := p.halfRank
  let S := s.index.index
  let A := p.emptyNum
  let B := p.emptyDen
  let C := p.mainNum
  let D := p.mainDen
  le z (idx r) ⋏ weightFloor p.marked (idx u) (var 0) (idx b) j (idx r) ⋏
    weightFloor p.rest (monus (idx f) (idx u)) (var 0) (idx w) j (idx r) ⋏
    le one H ⋏ le H (pw two (idx X)) ⋏ le one R ⋏
    normTest A B C D (S.U*S.F) (idx f) (idx Y*mainJets p.marked p.rest
      (idx u) (idx f) (var 0) z (idx M) (idx L) (idx E) (idx V)) R ⋏
    dvd B (H*A) ⋏ floorReadings S p.values C D ⋏
    lt m S.N ⋏ dvd (B*C) (H*A*D*pw (fact m) k)

theorem NormInput.checks_of_readings (p : NormInput) (s : Scale)
    (u f b w r X Y M L V E H R m k : PTm 1)
    (ht : Γ ⊢[PRAAx] le one (s.index.index.U*s.index.index.F))
    (mesh : Γ ⊢[PRAAx] le (p.size H) (pw two (atIndex (atIndex M))))
    (h : Γ ⊢[PRAAx] p.readings s u f b w r X Y M L V E H R m k) :
    Γ ⊢[PRAAx] (p.calibrated s f H R).checks s u f b w r X Y M L V E := by
  dsimp only [readings] at h
  ipra_rcases h as ⟨z,marked,rest,hh,small,hr,tests,div,read,cut,support⟩
  have arch := norm_comparison ht hr hh small tests
  have finite := priced_ratio (Common.one_le_mul _ _ hh tests.andE₁) tests.andE₂.andE₁
    tests.andE₂.andE₂.andE₁ tests.andE₂.andE₂.andE₂.andE₁ div read cut support mesh
  exact .andI z (.andI marked (.andI rest (.andI arch finite)))

#print axioms norm_comparison
#print axioms NormInput.checks_of_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
