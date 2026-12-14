import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.FiniteSeries.JetWeights

/-! # Transfer a divided-power identity to ordinary coefficients

Any diagonal system of weights taking the binomial product to the
Cauchy product and starting at one induces a ring homomorphism.
The raw coefficient codes need not be canonical. -/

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

open TableRing

variable (c : TableContext Γ) (w : PTm 2) (t : PTm n)

private theorem weights_reduce (X Y : PTm n) (h : Γ ⊢[PRAAx] reduceTable c X ≐ reduceTable c Y) :
    Γ ⊢[PRAAx] reduceTable c (jetWeights w c.q c.F c.N t X) ≐
      reduceTable c (jetWeights w c.q c.F c.N t Y) :=
  (jet_weights_act w _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqSymm.eqTrans
    ((jet_weights_congr w _ _ _ _ h).eqTrans (jet_weights_act w _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF))

def weightMap (x : Carrier c) : Jet c :=
  ⟨Quotient.map (jetWeights w c.q c.F c.N t) (weights_reduce c w t) x⟩

theorem weight_map_table (X : PTm n) :
    weightMap c w t (ofTable c X) = ofJet c (jetWeights w c.q c.F c.N t X) := rfl

theorem weight_map_const (a : PTm n) (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one) :
    weightMap c w t (ofTable c (jetConst c.q c.F c.N a)) = ofJet c (jetConst c.q c.F c.N a) :=
  (of_jet_congr c (jet_weights_const w _ _ _ _ _ hw)).trans (congrArg Jet.mk (of_table_scale_one c _))

theorem weight_map_rescale (z X : PTm n) :
    weightMap c w t (ofTable c (jetRescale c.q c.F c.R c.S c.N z X)) =
      ofJet c (jetRescale c.q c.F c.R c.S c.N z (jetWeights w c.q c.F c.N t X)) :=
  of_jet_congr c (jet_weights_rescale w _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)

variable [ModularCoefficients]

def weightHom (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let W := jetWeights w c.q c.F c.N t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S c.N X Y) ≐ jetMul c.q c.F c.R c.S c.N (W X) (W Y)) :
    Carrier c →+* Jet c where
  toFun := weightMap c w t
  map_zero' := of_jet_congr c (jet_weights_zero w _ _ _ _)
  map_one' := weight_map_const c w t _ hw
  map_add' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_jet_congr c (jet_weights_add w _ _ _ _ _ _ (table_modulus_pos c))
  map_mul' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_jet_congr c (hm _ _)

#print axioms weight_map_table
#print axioms weight_map_const
#print axioms weight_map_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
