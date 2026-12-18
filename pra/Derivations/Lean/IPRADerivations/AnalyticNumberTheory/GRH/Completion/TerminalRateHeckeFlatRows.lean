import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePowerReadings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormComparison

/-! # Build the main norm rows from positive integer coordinates

An empty row is given by its cleared integral value, a main row by
the two coordinates of its positive rational norm. The local value
is computed at the chart's clearing power. The two weight programs
give offsets from the lower endpoints of the lift intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FactorialSupport (ratioBelow)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Scale atIndex atPair floor_power_readings powerReadings)

structure FlatRows where
  rank : PTm 1
  cleared : PTm 1
  numerator : PTm 2
  denominator : PTm 2
  marked : PTm 2
  rest : PTm 2

namespace FlatRows

variable {Γ : List (Fm PTm 1)}

def lower (w r : PTm 1) :=
  let j := succ (fstT (sndT (var 0 : PTm 1)))
  monus (liftWeight w j r+r) (num 5*r)

def weights (w r : PTm 1) (δ : PTm 2) := Syn.shift (lower w r)+δ

theorem weights_floor (w r u : PTm 1) (δ : PTm 2) :
    Γ ⊢[PRAAx] weightFloor (weights w r δ) u (var 0) w (succ (fstT (sndT (var 0)))) r := by
  unfold weightFloor
  ipra_enter [_hi]
  ipra_scope i sh Δ shifting [w,r]
  have gap := Common.le_add_monus (Γ := Δ)
    (liftWeight w' (succ (fstT (sndT (var 1)))) r'+r') (num 5*r')
  change Δ ⊢[PRAAx] le (liftWeight w' (succ (fstT (sndT (var 1)))) r'+r')
    (inst2 (weights w r δ) (var 0) (var 1)+num 5*r')
  rw [inst2_vars]
  simp only [weights,Syn.shift,lower,PTm.subst_monus,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
    PTm.subst_num,subst_liftWeight,subst_fstT,subst_sndT,Syn.subst_var]
  exact le_trans gap (le_congr (.eqRefl _) (add_comm _ _) (add_le_add₂ (le_refl _) (le_add_right _ _)))

def idx (x : PTm 1) := atIndex (atIndex x)

variable (d : FlatRows) (s : Inputs) (x q p : PTm 1)

def input (b w c : PTm 1) : NormInput :=
  let r := idx (auxiliaryRank x)
  let z := monus r (monus r d.rank)
  let H := flatFactor (idx q) (idx p) r (idx (fullCount s.leftModulus x)) z
  ⟨powerReadings (succ d.numerator) (succ d.denominator) (atIndex c),
    weights (idx b) r d.marked, weights (idx w) r d.rest, z,
    one, succ d.cleared, H, atPair (succ d.numerator), atPair (succ d.denominator), ZT.ofNat zero⟩

def comparisonWith (S : Scale) (u b w Y M L V E : PTm 1) (support : Fm PTm 1) :=
  let A := d.input s x q p b w S.c
  let f := idx (fullCount s.leftModulus x)
  let T := S.index.index.U*S.index.index.F
  let J := idx Y*mainJets A.marked A.rest (idx u) f (var 0) A.halfRank (idx M) (idx L) (idx E) (idx V)
  let e := normExponent T f J
  le (A.emptyNum*A.mainDen*pw (two*T) e) (A.emptyDen*A.mainNum*pw (pred (two*T)) e) ⋏
    support

def comparison (S : Scale) (u b w Y M L V E : PTm 1) :=
  d.comparisonWith s x q p S u b w Y M L V E (lt (atPair (succ d.numerator)) S.index.index.N)

def supportedComparison (S : Scale) (u b w Y M L V E : PTm 1) :=
  d.comparisonWith s x q p S u b w Y M L V E
    (ratioBelow (atPair (succ d.numerator)) (atPair (succ d.denominator)) S.index.index.N)

theorem tested_with {support : Fm PTm 1} (S : Scale) (u b w Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (ht : Γ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F))
    (test : Γ ⊢[PRAAx] d.comparisonWith s x q p S u b w Y M L V E support) :
    Γ ⊢[PRAAx] (d.input s x q p b w S.c).flatTestsWith s x q p S u b w Y M L V E
      (two*(S.index.index.U*S.index.index.F)) support := by
  let A := d.input s x q p b w S.c
  let r := idx (auxiliaryRank x)
  let f := idx (fullCount s.leftModulus x)
  let J := idx Y*mainJets A.marked A.rest (idx u) f (var 0) A.halfRank (idx M) (idx L) (idx E) (idx V)
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
  have hh : Γ ⊢[PRAAx] le one A.emptyDen :=
    Common.one_le_mul _ _ (total_pos (r*(num 5*r)) f hq hp) (pw_one_le pos _)
  have hc : Γ ⊢[PRAAx] le one A.mainNum := Common.one_le_succ _
  have hd : Γ ⊢[PRAAx] le one A.mainDen := Common.one_le_succ _
  have cost := norm_of_power (J := J) (f := f) ht (Common.one_le_succ d.cleared) hh hc hd test.andE₁
  have read := floor_power_readings S.index (succ d.numerator) (succ d.denominator) hc hd
  have div := dvd_of_eq' (w := A.emptyNum) (Common.pos_of_one_le hh) (.eqRefl _)
  exact .andI (Common.monus_le_self r (monus r d.rank))
    (.andI (weights_floor (idx b) r (idx u) d.marked)
      (.andI (weights_floor (idx w) r (monus f (idx u)) d.rest)
        (.andI cost (.andI div (.andI read test.andE₂)))))

theorem tested (S : Scale) (u b w Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (ht : Γ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F))
    (test : Γ ⊢[PRAAx] d.comparison s x q p S u b w Y M L V E) :
    Γ ⊢[PRAAx] (d.input s x q p b w S.c).flatTests s x q p S u b w Y M L V E
      (two*(S.index.index.U*S.index.index.F)) :=
  d.tested_with s x q p S u b w Y M L V E hq hp ht test

theorem supported_tested (S : Scale) (u b w Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (ht : Γ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F))
    (test : Γ ⊢[PRAAx] d.supportedComparison s x q p S u b w Y M L V E) :
    Γ ⊢[PRAAx] (d.input s x q p b w S.c).supportedTests s x q p S u b w Y M L V E
      (two*(S.index.index.U*S.index.index.F)) :=
  d.tested_with s x q p S u b w Y M L V E hq hp ht test

#print axioms supported_tested
#print axioms weights_floor
#print axioms tested

end FlatRows
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
