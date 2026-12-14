import IPRADerivations.Algebra.DividedPowers.OrdinaryLogSecond
import IPRADerivations.Algebra.FiniteSeries.LogOuterVelocity
import IPRADerivations.Algebra.FiniteSeries.LogWeightRescale
import IPRADerivations.Algebra.FiniteSeries.LogWeightDilation

/-! # Substitution into the two finite logarithmic sums

Use Y(pz) in both differential identities. The outer sum at this
argument is the dilation of the sum at Y. The final equality retains
the p³ multiplier and all coefficient actions. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [ModularCoefficients]

theorem log_second_dilation (p h F R S d U X Y W ω χ B G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hi : Γ ⊢[PRAAx] le one (pred (pw p two)))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred (pw p two)) ≐ coeffScale (pw p h) F p U)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) (jetDilation (pw p h) F (succ d) p Y) one)
    (law : Γ ⊢[PRAAx] logDifferentialLaw p h F d W ω)
    (sw : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred (pw p two)) zero W)
    (sc : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred (pw p two)) (pred p) χ)
    (speed : let q := pw p h
      let N := succ d
      let act := jetAct q F R S N X
      let Z := indeterminateJet q F R S N
      Γ ⊢[PRAAx] jetEuler q F N (act (jetDilation q F N p Y)) ≐
        jetMul q F R S N (jetScale q F N p (act Z)) B)
    (inv : let q := pw p h
      let N := succ d
      let T := jetAct q F R S N X (jetDilation q F N p Y)
      Γ ⊢[PRAAx] jetMul q F R S N (evalJet q F R S d N T W) B ≐ jetUnit q F R S N)
    (signed : let q := pw p h
      let N := succ d
      let T := jetAct q F R S N X (jetDilation q F N p Y)
      Γ ⊢[PRAAx] jetMul q F R S N (evalJet q F R S d N T χ) B ≐ jetScale q F N (pred q) G) :
    let q := pw p h
    let N := succ d
    let H := logOuterSum p h F R S N d U Y χ ω
    let L := jetAct q F R S N (coeffPower q F R S X (p+one)) (jetDilation q F N p H)
    let E := jetEuler q F N
    Γ ⊢[PRAAx] E (jetAdd q F N (E L) (jetScale q F N (pred q) L)) ≐
      logSecondTarget q F R S N p X G := by
  intro q N H L E
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  let c : TableContext Γ := ⟨q,F,R,S,N,hq,hF,hR⟩
  let J := jetDilation q F N p Y
  let ev := evalJet q F R S d N (jetAct q F R S N X J)
  have inner := log_inner_euler_rescale p h F R S d U X J χ hp h₃ hh hF hR root
    (jet_vanish_act _ _ _ _ _ _ _ _ low) sc
  have deriv := log_outer_velocity p h F R S d U X J χ W ω hp h₃ hh hF hR root low law hi sw
  have dil := log_outer_dilation p h F R S N d U Y χ ω p hq hF hR
  exact jet_log_second c p X J (logInnerSum p h F R S N d U J χ) (ev W) B
    (jetDilation q F N p H) (ev χ) G (le_trans Common.one_le_two hp.andE₁)
    speed inv signed ((jet_euler_congr _ _ _ dil).eqTrans deriv) inner

#print axioms log_second_dilation

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
