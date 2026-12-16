import IPRADerivations.Algebra.DividedPowers.OrdinaryMap

/-! # Restriction of ordinary jets to a shorter truncation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength of_table_sequence_long)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)

def restrictJet : Jet c →+* Jet (atLength c i) where
  toFun a := ⟨TableRing.restrict c i hi a.val⟩
  map_zero' := congrArg Jet.mk (map_zero (TableRing.restrict c i hi))
  map_one' := congrArg Jet.mk (map_one (TableRing.restrict c i hi))
  map_add' a b := congrArg Jet.mk (map_add (TableRing.restrict c i hi) a.val b.val)
  map_mul' a b := by
    induction a using jet_ind c
    induction b using jet_ind c
    exact congrArg Jet.mk (of_table_sequence_long (atLength c i) _ c.N _ hi)

theorem restrict_jet (X : PTm n) :
    restrictJet c i hi (ofJet c X) = ofJet (atLength c i) X := rfl

theorem restrict_constant (a : PTm n) :
    restrictJet c i hi (constant c a) = constant (atLength c i) a :=
  congrArg Jet.mk (TableRing.of_table_const_long (atLength c i) _ _ hi)

theorem restrict_indeterminate :
    restrictJet c i hi (ofJet c (indeterminateJet c.q c.F c.R c.S c.N)) =
      ofJet (atLength c i) (indeterminateJet c.q c.F c.R c.S i) :=
  congrArg Jet.mk (of_table_sequence_long (atLength c i) _ c.N _ hi)

#print axioms restrictJet

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
