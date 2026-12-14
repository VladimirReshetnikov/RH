import IPRADerivations.Algebra.DividedPowers.OrdinaryLogSecond
import IPRADerivations.Algebra.FiniteSeries.RamifiedInnerEuler
import IPRADerivations.Algebra.FiniteSeries.RamifiedLogEuler
import IPRADerivations.Algebra.FiniteSeries.RamifiedDifferentialProduct
import IPRADerivations.Algebra.FiniteSeries.LogOuterVelocity

/-! # Second derivative of the ramified logarithmic sum

Write ρ = X^(p−1) and ρ² = pU. One factor ρ is needed in the
inner Euler identity. This is exactly the factor in the general
jet calculation, so the signed second derivative works without
any invertibility condition on the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

theorem ramified_log_second (p h F R S d X ρ U V Y W ω χ B G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (base : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred p) ≐ ρ)
    (unit : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hi : Γ ⊢[PRAAx] le one (pred p))
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) (jetDilation (pw p h) F (succ d) p Y) one)
    (law : Γ ⊢[PRAAx] ramifiedDifferentialLaw (pw p h) F R S d (pred p) ρ W ω)
    (sw : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred p) zero W)
    (sc : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred p) zero χ)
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
    let H := ramifiedOuterSum p h F R S N d ρ U V Y χ ω
    let L := jetAct q F R S N (coeffPower q F R S X (p+one)) (jetDilation q F N p H)
    let E := jetEuler q F N
    Γ ⊢[PRAAx] E (jetAdd q F N (E L) (jetScale q F N (pred q) L)) ≐
      logSecondTarget q F R S N p X G := by
  intro q N H L E
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  let c : TableContext Γ := ⟨q,F,R,S,N,hq,hF,hR⟩
  let J := jetDilation q F N p Y
  let ev := evalJet q F R S d N (jetAct q F R S N X J)
  have inner := ramified_inner_euler p h F R S d X ρ U V J χ hp h3 hh hF hR root base unit hi
    (jet_vanish_act _ _ _ _ _ _ _ _ low) sc
  have dil := ramified_outer_dilation p h F R S N d ρ U V Y χ ω p hq hF hR
  refine jet_log_second c p X J (ramifiedInnerSum p h F R S N d ρ U V J χ) (ev W) B
    (jetDilation q F N p H) (ev χ) G (le_trans Common.one_le_two hp.andE₁)
    speed inv signed ?_ ((jet_act_congr _ _ _ _ _ base (.eqRefl _)).eqTrans inner)
  have van := jet_euler_vanish _ _ _ _ _ low
  have replace := ramified_differential_product p h F R S d ρ X J W ω _ hq hF hR base low van law hi sw
  refine (jet_euler_congr _ _ _ dil).eqTrans ?_
  refine (ramified_outer_euler p h F R S N d ρ U V J χ ω hp h3 hh hF hR root).eqTrans ?_
  exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((jet_mul_congr _ _ _ _ _ (.eqRefl _) replace).eqTrans
      (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm)

#print axioms ramified_log_second

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
