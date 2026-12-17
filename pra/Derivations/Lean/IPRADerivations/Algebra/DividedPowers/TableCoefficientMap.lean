import IPRADerivations.Algebra.DividedPowers.TableMap
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableDifferential
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # A coefficient homomorphism induces a ring homomorphism of table rings

`Carrier c` is the ring of divided-power tables of length `c.N` over the
coefficient packet `(c.q, c.F, c.R, c.S)`. Let `f` be a coefficient
homomorphism from the packet of `c` to the packet of `b`, and let
`b.N ≤ c.N`. Applying `f` to every entry is a ring homomorphism

  `coefficientMap : Carrier c →+* Carrier b`.

The modulus, the packet and the length may all change. With the identity
map this is `restrict`; with equal lengths it is the change of coefficients.
Its values on classes, constants and slopes:

* `coefficientMap_table`: the class of `A` goes to the class of `jetMap f A`;
* `coefficientMap_table_long`: the same with `jetMap` of any length `≥ b.N`;
* `coefficientMap_constant`: the constant `a` goes to the constant `f a`;
* `coefficientMap_slope`: the slope of `A` goes to the slope of
  `jetMap f (succ c.N) x A`.

So an identity of the table ring written with classes, constants and slopes
is transported by `map_add`, `map_mul` and these four rules. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (len : Γ ⊢[PRAAx] le b.N c.N)

include hom len in
/-- The image of a table does not depend on the representative of its class. -/
theorem map_reduced_table (A : PTm n) :
    ofTable b (jetMap f c.N x (reduceTable c A)) = ofTable b (jetMap f c.N x A) := by
  have act : Γ ⊢[PRAAx] jetMap f c.N x (reduceTable c A) ≐
      jetAct b.q b.F b.R b.S c.N (coeffUnit b.q b.F b.R b.S) (jetMap f c.N x A) := by
    refine (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    ipra_rw [hom.andE₂.andE₁] using [subst_jetAct]
  exact (of_table_congr b act).trans
    ((of_table_sequence_long b _ c.N _ len).trans (of_table_reduced b _))

variable [ModularCoefficients]

/-- Apply a coefficient homomorphism to every entry of a table. -/
def coefficientMap : Carrier c →+* Carrier b where
  toFun := Quotient.lift (fun A => ofTable b (jetMap f c.N x A)) fun A B h =>
    (map_reduced_table c b f x hom len A).symm.trans
      ((of_table_congr b (jet_map_congr f _ _ h)).trans (map_reduced_table c b f x hom len B))
  map_zero' := (of_table_congr b (jet_map_zero f _ _ _ _ _ _ _ _ _ _ hom)).trans
    ((of_table_sequence_long b _ c.N _ len).trans (of_table_zero b))
  map_one' := (of_table_congr b (jet_map_unit f _ _ _ _ _ _ _ _ _ _ hom)).trans
    (of_table_unit_long b c.N len)
  map_mul' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (of_table_congr b (jet_map_table_mul f _ _ _ _ _ _ _ _ _ _ _ _
      (table_modulus_pos c) (table_modulus_pos b) hom)).trans (of_table_mul_long b c.N _ _ len)
  map_add' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (of_table_congr b (jet_map_add f _ _ _ _ _ _ _ _ _ _ _ _ hom)).trans
      (of_table_add_long b c.N _ _ len)

theorem coefficientMap_table (A : PTm n) :
    coefficientMap c b f x hom len (ofTable c A) = ofTable b (jetMap f c.N x A) := rfl

omit [ModularCoefficients] in
include len in
private theorem map_long (M A : PTm n) (hM : Γ ⊢[PRAAx] le b.N M) :
    ofTable b (jetMap f c.N x A) = ofTable b (jetMap f M x A) := by
  apply of_table_prefix
  ipra_enter [hi] with [len,hM] using [subst_jetMap]
  exact (jet_map_at f _ _ _ _ (lt_of_lt_of_le hi len)).eqTrans
    (jet_map_at f _ _ _ _ (lt_of_lt_of_le hi hM)).eqSymm

/-- The image of a class, with the map applied at any length that covers the target. -/
theorem coefficientMap_table_long (M A : PTm n) (hM : Γ ⊢[PRAAx] le b.N M) :
    coefficientMap c b f x hom len (ofTable c A) = ofTable b (jetMap f M x A) :=
  map_long c b f x len M A hM

theorem coefficientMap_constant (a : PTm n) :
    coefficientMap c b f x hom len (constantTable c a) = constantTable b (inst2 f a x) :=
  (of_table_congr b (jet_map_const f _ _ _ _ _ _ _ _ _ _ _ hom)).trans
    (of_table_const_long b c.N _ len)

/-- The image of a slope is the slope of the image, read one entry further. -/
theorem coefficientMap_slope (A : PTm n) :
    coefficientMap c b f x hom len (slope c A) = slope b (jetMap f (succ c.N) x A) := by
  apply of_table_prefix
  ipra_enter [hi] with [len] using [subst_jetMap,subst_tableDiff]
  have long := lt_of_lt_of_le hi len
  refine (jet_map_at f _ _ _ _ long).eqTrans (Prf.eqTrans ?_ (table_diff_at _ _ _ hi).eqSymm)
  refine (congrInst2 f (table_diff_at _ _ _ long) (.eqRefl _)).eqTrans ?_
  exact (jet_map_at f _ _ _ _ (Common.succ_le_succ long)).eqSymm

#print axioms map_reduced_table
#print axioms coefficientMap
#print axioms coefficientMap_table
#print axioms coefficientMap_table_long
#print axioms coefficientMap_constant
#print axioms coefficientMap_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
