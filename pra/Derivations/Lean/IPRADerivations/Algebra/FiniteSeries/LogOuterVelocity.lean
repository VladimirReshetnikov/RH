import IPRADerivations.Algebra.FiniteSeries.LogDifferentialProduct
import IPRADerivations.Algebra.FiniteSeries.LogWeightEuler

/-! # Evaluate the logarithmic differential in the outer Euler equation

Preserve the final Euler factor while replacing the sparse sum.
Its order covers the missing coefficient at the truncation boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_vanish (q F N Y b : PTm n) (low : Γ ⊢[PRAAx] jetVanish q F N Y b) :
    Γ ⊢[PRAAx] jetVanish q F N (jetEuler q F N Y) b := by
  unfold jetVanish
  ipra_enter [hi,early] with [low] using [subst_jetVanish,subst_jetEuler,subst_entry,subst_coeffZero]
  refine (jet_euler_at _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_vanish_at _ _ _ _ _ _ low hi early)).eqTrans
    (scalar_zero_vec _ _ _)

variable [ModularCoefficients]

theorem log_outer_velocity (p h F R S d U X Y χ W ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : let q := pw p h
      Γ ⊢[PRAAx] coeffPower q F R S X (pred (pw p two)) ≐ coeffScale q F p U)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) Y one)
    (law : Γ ⊢[PRAAx] logDifferentialLaw p h F d W ω)
    (hi : Γ ⊢[PRAAx] le one (pred (pw p two)))
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred (pw p two)) zero W) :
    let q := pw p h
    let N := succ d
    let E := jetEuler q F N
    let mul := jetMul q F R S N
    let Z := jetAct q F R S N X Y
    let A := logInnerSum p h F R S N d U Y χ
    Γ ⊢[PRAAx] E (logOuterSum p h F R S N d U Y χ ω) ≐
      mul (mul A (evalJet q F R S d N Z W)) (E Y) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have van := jet_euler_vanish _ _ _ _ _ low
  have replace := log_differential_product p h F R S d U X Y W ω _ hp hq hF hR root low van law hi supp
  refine (log_outer_euler _ _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR).eqTrans ?_
  exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((jet_mul_congr _ _ _ _ _ (.eqRefl _) replace).eqTrans
      (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm)

#print axioms jet_euler_vanish
#print axioms log_outer_velocity

end LeanProofs.IPRA.Algebra.FiniteSeries
