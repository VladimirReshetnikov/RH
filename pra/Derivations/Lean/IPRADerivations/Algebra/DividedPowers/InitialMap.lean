import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative
import IPRADerivations.Algebra.FiniteSeries.CoefficientMap

/-! # Transport constant-table identities along a coefficient map

Taking the initial row followed by a coefficient homomorphism and
the constant inclusion gives a ring homomorphism. Only the source
needs a row at zero. The target modulus and length can both change. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)

include hom in
theorem map_unit_product (A : PTm n) :
    Γ ⊢[PRAAx] inst2 f (coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) A) x ≐
      coeffMul b.q b.F b.R b.S (coeffUnit b.q b.F b.R b.S) (inst2 f A x) :=
  (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (mul_pair_congr _ _ _ _ hom.andE₂.andE₁ (.eqRefl _))

include hom in
theorem FixedCoefficient.map {A : PTm n} (h : FixedCoefficient c A) :
    FixedCoefficient b (inst2 f A x) :=
  (map_unit_product c b f x hom A).eqSymm.eqTrans (congrInst2 f h (.eqRefl x))

variable [ModularCoefficients] (hn : Γ ⊢[PRAAx] le one c.N)

def initialMap : Carrier c →+* Carrier b where
  toFun := Quotient.lift (fun A => constantTable b (inst2 f (entry A zero) x)) (by
    intro A B h
    have read (Z : PTm n) : constantTable b (inst2 f (entry (reduceTable c Z) zero) x) =
        constantTable b (inst2 f (entry Z zero) x) := by
      have eq := (congrInst2 f (jet_act_at c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S)
        Z zero hn) (.eqRefl x)).eqTrans (map_unit_product c b f x hom _)
      exact (constant_table_congr b eq).trans
        ((constant_table_mul b _ _).trans (_root_.one_mul _))
    have eq := entry_congr (show Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B from h) (.eqRefl zero)
    exact (read A).symm.trans ((constant_table_congr b (congrInst2 f eq (.eqRefl x))).trans (read B)))
  map_zero' := (constant_table_congr b
    ((congrInst2 f (jet_zero_at _ _ _ zero hn) (.eqRefl x)).eqTrans hom.andE₁)).trans
      (constant_table_zero b)
  map_one' := constant_table_congr b ((congrInst2 f
    ((sequence_decode constantBody (i := zero) hn).eqTrans (constant_zero _ _ _)) (.eqRefl x)).eqTrans
      hom.andE₂.andE₁)
  map_add' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (constant_table_congr b ((congrInst2 f (jet_add_at _ _ _ _ _ _ hn) (.eqRefl x)).eqTrans
      (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom))).trans (constant_table_add b _ _)
  map_mul' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (constant_table_congr b ((congrInst2 f (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) hn)
      (.eqRefl x)).eqTrans (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom))).trans (constant_table_mul b _ _)

theorem initialMap_table (A : PTm n) :
    initialMap c b f x hom hn (ofTable c A) = constantTable b (inst2 f (entry A zero) x) := rfl

theorem initialMap_constant (A : PTm n) :
    initialMap c b f x hom hn (constantTable c A) = constantTable b (inst2 f A x) :=
  constant_table_congr b (congrInst2 f
    ((sequence_decode constantBody (i := zero) hn).eqTrans (constant_zero _ _ _)) (.eqRefl x))

#print axioms map_unit_product
#print axioms FixedCoefficient.map
#print axioms initialMap
#print axioms initialMap_table
#print axioms initialMap_constant

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
