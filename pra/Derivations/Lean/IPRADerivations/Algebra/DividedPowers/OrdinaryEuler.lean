import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.FiniteSeries.JetEulerProduct

/-! # Euler differentiation on the ordinary jet ring

Multiplication by the degree commutes with normalization, so the
operator descends to provable equality after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem jet_euler_of_eq {A B : PTm n} (h : ofJet c A = ofJet c B) :
    ofJet c (jetEuler c.q c.F c.N A) = ofJet c (jetEuler c.q c.F c.N B) := by
  apply (of_jet_eq c).2
  have step (X : PTm n) : Γ ⊢[PRAAx] jetEuler c.q c.F c.N (reduceTable c X) ≐
      reduceTable c (jetEuler c.q c.F c.N X) :=
    jet_euler_act _ _ _ _ _ _ _ (table_modulus_pos c) c.hF
  exact (step A).eqSymm.eqTrans ((jet_euler_congr _ _ _ ((of_jet_eq c).1 h)).eqTrans (step B))

def eulerD (A : Jet c) : Jet c :=
  Quotient.lift (s := TableRing.tableSetoid c)
    (fun X => ofJet c (jetEuler c.q c.F c.N X))
    (fun _ _ h => jet_euler_of_eq c ((of_jet_eq c).2 h)) A.val

theorem eulerD_ofJet (A : PTm n) :
    eulerD c (ofJet c A) = ofJet c (jetEuler c.q c.F c.N A) := rfl

theorem eulerD_add (A B : Jet c) :
    eulerD c (A+B) = eulerD c A + eulerD c B := by
  induction A using jet_ind c
  induction B using jet_ind c
  exact of_jet_congr c (jet_euler_add _ _ _ _ _ (table_modulus_pos c))

theorem eulerD_neg (A : Jet c) : eulerD c (-A) = -eulerD c A := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_euler_scale _ _ _ _ _ (table_modulus_pos c))

theorem eulerD_mul (A B : Jet c) :
    eulerD c (A*B) = eulerD c A * B + A * eulerD c B := by
  induction A using jet_ind c
  induction B using jet_ind c
  exact of_jet_congr c (jet_euler_mul _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)

variable [ModularCoefficients]

theorem eulerD_const (a : PTm n) :
    eulerD c (ofJet c (jetConst c.q c.F c.N a)) = 0 :=
  of_jet_congr c (jet_euler_const _ _ _ _ (table_modulus_pos c))

theorem eulerD_one : eulerD c 1 = 0 :=
  of_jet_congr c (jet_euler_unit _ _ _ _ _ (table_modulus_pos c))

theorem eulerD_sub (A B : Jet c) :
    eulerD c (A-B) = eulerD c A - eulerD c B := by
  rw [sub_eq_add_neg, eulerD_add, eulerD_neg, sub_eq_add_neg]

#print axioms jet_euler_of_eq
#print axioms eulerD_ofJet
#print axioms eulerD_add
#print axioms eulerD_neg
#print axioms eulerD_mul
#print axioms eulerD_const
#print axioms eulerD_one
#print axioms eulerD_sub

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
