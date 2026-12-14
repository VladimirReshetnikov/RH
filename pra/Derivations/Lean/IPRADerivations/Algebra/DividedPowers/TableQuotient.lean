import IPRADerivations.Algebra.DividedPowers.TableReduction

/-! # Quotient of divided-power tables by provable equality after reduction

No interpretation of the terms is used. The equivalence relation
is itself defined using iPRA derivations in the given context. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

def tableSetoid : Setoid (PTm n) where
  r X Y := Γ ⊢[PRAAx] reduceTable c X ≐ reduceTable c Y
  iseqv := ⟨fun _ => .eqRefl _, Prf.eqSymm, Prf.eqTrans⟩

def Carrier : Type := Quotient (tableSetoid c)

def ofTable (A : PTm n) : Carrier c := Quotient.mk _ A

theorem of_table_eq {A B : PTm n} :
    ofTable c A = ofTable c B ↔ (Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem of_table_congr {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    ofTable c A = ofTable c B :=
  (of_table_eq c).2 (reduce_table_congr c h)

theorem of_table_exact {A B : PTm n} (ha : Γ ⊢[PRAAx] reduceTable c A ≐ A)
    (hb : Γ ⊢[PRAAx] reduceTable c B ≐ B) (h : ofTable c A = ofTable c B) :
    Γ ⊢[PRAAx] A ≐ B := ha.eqSymm.eqTrans (((of_table_eq c).1 h).eqTrans hb)

theorem table_ind {motive : Carrier c → Prop}
    (h : ∀ A, motive (ofTable c A)) (a : Carrier c) : motive a :=
  Quotient.ind h a

instance : Zero (Carrier c) := ⟨ofTable c (jetZero c.q c.F c.N)⟩
instance : One (Carrier c) := ⟨ofTable c (jetUnit c.q c.F c.R c.S c.N)⟩

instance : Add (Carrier c) :=
  ⟨Quotient.map₂ (jetAdd c.q c.F c.N) fun _ _ ha _ _ hb =>
    (reduce_table_add c _ _).eqTrans ((jet_add_congr _ _ _ ha hb).eqTrans (reduce_table_add c _ _).eqSymm)⟩

instance : Mul (Carrier c) :=
  ⟨Quotient.map₂ (tableMul c.q c.F c.R c.S c.N) fun _ _ ha _ _ hb =>
    (reduce_table_mul c _ _).eqTrans
      ((table_mul_congr _ _ _ _ _ ha hb).eqTrans (reduce_table_mul c _ _).eqSymm)⟩

instance : Neg (Carrier c) :=
  ⟨Quotient.map (jetScale c.q c.F c.N (pred c.q)) fun _ _ ha =>
    (reduce_table_scale c _ _).eqTrans
      ((jet_scale_congr _ _ _ (.eqRefl _) ha).eqTrans (reduce_table_scale c _ _).eqSymm)⟩

#print axioms of_table_eq
#print axioms of_table_congr
#print axioms of_table_exact
#print axioms table_ind

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
