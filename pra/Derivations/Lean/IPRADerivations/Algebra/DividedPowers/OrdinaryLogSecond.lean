import IPRADerivations.Algebra.DividedPowers.OrdinarySecondTarget
import IPRADerivations.Algebra.DividedPowers.OrdinarySecondReduction
import IPRADerivations.Algebra.DividedPowers.EulerLogDerivative
import IPRADerivations.Algebra.FiniteSeries.JetEulerMonomial

/-! # Second derivative comparison for packed series

Pass the five cleared identities to the ordinary jet ring, apply
the two differentiations there, and return to provable equality
of the original representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem jet_log_second (p X J A W B H χ G : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (speed : let Z := indeterminateJet c.q c.F c.R c.S c.N
      let act := jetAct c.q c.F c.R c.S c.N X
      Γ ⊢[PRAAx] jetEuler c.q c.F c.N (act J) ≐
        jetMul c.q c.F c.R c.S c.N (jetScale c.q c.F c.N p (act Z)) B)
    (inv : Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S c.N W B ≐ jetUnit c.q c.F c.R c.S c.N)
    (signed : Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S c.N χ B ≐ jetScale c.q c.F c.N (pred c.q) G)
    (outer : let E := jetEuler c.q c.F c.N
      let mul := jetMul c.q c.F c.R c.S c.N
      Γ ⊢[PRAAx] E H ≐ mul (mul A W) (E J))
    (inner : let E := jetEuler c.q c.F c.N
      let M := coeffPower c.q c.F c.R c.S X (pred p)
      Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S c.N M (E A) ≐
        jetMul c.q c.F c.R c.S c.N (jetScale c.q c.F c.N p χ) (E J)) :
    let L := jetAct c.q c.F c.R c.S c.N (coeffPower c.q c.F c.R c.S X (p+one)) H
    let E := jetEuler c.q c.F c.N
    Γ ⊢[PRAAx] E (jetAdd c.q c.F c.N (E L) (jetScale c.q c.F c.N (pred c.q) L)) ≐
      logSecondTarget c.q c.F c.R c.S c.N p X G := by
  intro L E
  let Z := indeterminateJet c.q c.F c.R c.S c.N
  let M := coeffPower c.q c.F c.R c.S X (pred p)
  have z : eulerD c (ofJet c Z) = ofJet c Z :=
    of_jet_congr c (jet_euler_indeterminate _ _ _ _ _ c.hq c.hF c.hR)
  have v := of_jet_congr c
    ((jet_euler_act _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqSymm.eqTrans speed)
  rw [of_jet_act, of_jet_mul, of_jet_scale, of_jet_act, ← _root_.mul_assoc] at v
  have a := of_jet_congr c inner
  rw [of_jet_act, of_jet_mul, of_jet_scale] at a
  have result := euler_log_second c (scalar c p) (constant c X) (constant c M)
    (ofJet c Z) (ofJet c J) (ofJet c A) (ofJet c W) (ofJet c B) (ofJet c H)
    (ofJet c χ) (ofJet c G) (eulerD_const c _) (eulerD_const c _) (eulerD_const c _)
    z v (of_jet_congr c inv) (of_jet_congr c signed) (of_jet_congr c outer) a
  refine of_jet_exact c (reduce_euler_second c _ _ _) (reduce_second_target c _ _ _) ?_
  change eulerD c (eulerD c (ofJet c L) + -ofJet c L) = _
  unfold L
  rw [← sub_eq_add_neg, of_jet_act, constant_offset c X p hp, of_jet_second_target]
  exact result

#print axioms jet_log_second

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
