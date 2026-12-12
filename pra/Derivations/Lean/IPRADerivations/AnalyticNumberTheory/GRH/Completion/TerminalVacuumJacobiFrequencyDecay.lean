import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeDecay

/-! Uniform decay for the actual second frequency moment on a bounded
vertical band. The bound is useful when differentiating the holomorphic
Fourier section term by term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFrequencyDecay

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_tri zabs_scale zabs_neg)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_left)
open TerminalVacuumJacobiGaugeDecay (sample_decay)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (halfIndex wave)
open TerminalVacuumJacobiWaveRange (upper_argument)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def frequency (back : Bool) (N j : PTm n) (b : ZT n) := zabs (halfIndex (mode back N b j))

def momentCap (B : PTm n) := num 4*(succ B*succ B)*(num 3*C)

/-- The centered signed frequency is bounded uniformly on the band. -/
theorem frequency_upper (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] le (frequency back N j b) (two*(j+num 3+B)) := by
  let i := mode back N b j
  let t := halfIndex i
  let s := ZT.ofNat two*b
  have read : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat N*t) (wave N b i+-s) := by ipra_lc [wave,t,s]
  have e := ZT.toZ_eq read
  rw [ZT.toZ_add] at e
  have sum := zabs_tri e
  have norm := le_congr (zabs_scale N t) (congrAdd (.eqRefl _) ((zabs_neg s).eqTrans (zabs_scale two b))) sum
  have h := upper_argument back N j b hN
  have budget : Γ ⊢[PRAAx] le (zabs (wave N b i)+two*zabs b) (N*(two*(j+num 3+B))) := by
    ipra_le sl h+2*sl hB
  exact mul_le_cancel_at (Common.pos_of_one_le hN) (le_trans norm budget)

/-- The quadratic growth of the frequency fits a single dyadic factor. -/
theorem frequency_square (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hj₂ : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] le (frequency back N j b*frequency back N j b) (num 4*(succ B*succ B)*unit (num 3*j)) := by
  let L := j+num 3
  have scope : Γ ⊢[PRAAx] le (two*(j+num 3+B)) (two*succ B*L) := by
    unfold L
    ipra_le 2*𝔞 B*𝔞 j+4*𝔞 B
  have actual := le_trans (frequency_upper back N B j b hN hB) scope
  have hj := le_trans Common.one_le_two hj₂
  have leg : Γ ⊢[PRAAx] le L (two*succ j) := by unfold L; ipra_le sl hj
  have Lunit : Γ ⊢[PRAAx] le L (unit (succ j)) :=
    le_trans leg (le_congr (.eqRefl _) ((pw_succ two j).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_left two (RationalClosure.succ_le_two_pow j)))
  have exponent : Γ ⊢[PRAAx] le (succ j+succ j) (num 3*j) := by ipra_le sl hj₂
  have charge := le_trans
    (le_congr (.eqRefl _) (pw_add two (succ j) (succ j)).eqSymm (Common.mul_le_mul Lunit Lunit))
    (unit_monotone exponent)
  exact le_trans (Common.mul_le_mul actual actual)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left _ charge))

/-- The squared magnitude of the actual signed frequency leaves an
inverse geometric bound on the holomorphic summand. The only band
dependence is the fixed quadratic factor in the numerator. -/
theorem second_frequency_decay (back : Bool) (p q N c e H B j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hB : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hj : Γ ⊢[PRAAx] le (num 8) j) (late : Γ ⊢[PRAAx] le (num 6*j) q) :
    let f := frequency back N j b
    Γ ⊢[PRAAx] bounded
      (qmul (radiusPoint (f*f) one) (holomorphicSample p q N c e H a b (mode back N b j)))
      (momentCap B) (unit (num 3*j)) := by
  intro f
  let R := num 3*j
  have hr := unit_positive (Γ := Γ) R
  have source := sample_decay back p q N c e H j a b hN he scale hj late
  have w := frequency_square back N B j b hN hB (le_trans (by ipra_le!) hj)
  have prod := bounded_product_one_left (unit_positive (num 6*j)) (radius_bounded (f*f) one (le_refl one)) source
  have dbl : Γ ⊢[PRAAx] unit (num 6*j) ≐ unit R*unit R :=
    (congrAp2 powF (by unfold R; ipra_ring : Γ ⊢[PRAAx] num 6*j ≐ R+R) (.eqRefl two)).eqTrans (pw_add two R R)
  have paid : Γ ⊢[PRAAx] le ((f*f*(num 3*C))*unit R) (momentCap B*unit (num 6*j)) := by
    refine le_congr (.eqRefl _) (congrMul (.eqRefl _) dbl.eqSymm) ?_
    unfold momentCap
    ipra_le 3*𝔞(C)*𝔞(unit R)*sl w
  exact bounded_radius_mono _ _ _ _ _ (unit_positive (num 6*j)) hr paid prod

#print axioms frequency_upper
#print axioms frequency_square
#print axioms second_frequency_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFrequencyDecay
