import IPRADerivations.Algebra.DividedPowers.TableRing

/-! # Ordinary series on the same coefficient tables as divided powers

The equivalence relation reduces the first N entries just as for
derivative tables. The additive operations therefore carry over.
For ordinary coefficients the product is Cauchy convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem reduce_jet_mul (X Y : PTm n) :
    let mul := jetMul c.q c.F c.R c.S c.N
    Γ ⊢[PRAAx] reduceTable c (mul X Y) ≐ mul (reduceTable c X) (reduceTable c Y) := by
  have comm := jet_mul_comm (Γ := Γ) c.q c.F c.R c.S c.N
  refine (reduce_table_twice c _).eqSymm.eqTrans ?_
  refine (reduce_table_congr c ?_).eqTrans (jet_act_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm
  refine (reduce_table_congr c (comm _ _ (table_modulus_pos c) c.hF)).eqTrans ?_
  refine Prf.eqTrans ?_ (comm _ _ (table_modulus_pos c) c.hF)
  exact (jet_act_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm

structure Jet (c : TableContext Γ) where
  val : TableRing.Carrier c

def ofJet (A : PTm n) : Jet c := ⟨TableRing.ofTable c A⟩

theorem of_jet_eq {A B : PTm n} :
    ofJet c A = ofJet c B ↔ (Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B) :=
  ⟨fun h => (TableRing.of_table_eq c).1 (congrArg Jet.val h),
   fun h => congrArg Jet.mk ((TableRing.of_table_eq c).2 h)⟩

theorem of_jet_congr {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) : ofJet c A = ofJet c B :=
  congrArg Jet.mk (TableRing.of_table_congr c h)

theorem of_jet_exact {A B : PTm n} (ha : Γ ⊢[PRAAx] reduceTable c A ≐ A)
    (hb : Γ ⊢[PRAAx] reduceTable c B ≐ B) (h : ofJet c A = ofJet c B) :
    Γ ⊢[PRAAx] A ≐ B :=
  TableRing.of_table_exact c ha hb (congrArg Jet.val h)

theorem of_jet_reduced (A : PTm n) : ofJet c (reduceTable c A) = ofJet c A :=
  congrArg Jet.mk (TableRing.of_table_reduced c A)

theorem jet_ind {motive : Jet c → Prop}
    (h : ∀ A, motive (ofJet c A)) (a : Jet c) : motive a :=
  TableRing.table_ind c (motive := fun x => motive ⟨x⟩) h a.val

instance : Zero (Jet c) := ⟨⟨0⟩⟩
instance : One (Jet c) := ⟨⟨1⟩⟩
instance : Add (Jet c) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (Jet c) := ⟨fun a => ⟨-a.val⟩⟩
instance : Mul (Jet c) :=
  ⟨fun a b => ⟨Quotient.map₂ (jetMul c.q c.F c.R c.S c.N) (fun _ _ ha _ _ hb =>
      (reduce_jet_mul c _ _).eqTrans
        ((jet_mul_congr _ _ _ _ _ ha hb).eqTrans (reduce_jet_mul c _ _).eqSymm)) a.val b.val⟩⟩

theorem of_jet_zero : ofJet c (jetZero c.q c.F c.N) = 0 := rfl
theorem of_jet_one : ofJet c (jetUnit c.q c.F c.R c.S c.N) = 1 := rfl
theorem of_jet_add (A B : PTm n) :
    ofJet c (jetAdd c.q c.F c.N A B) = ofJet c A + ofJet c B := rfl
theorem of_jet_mul (A B : PTm n) :
    ofJet c (jetMul c.q c.F c.R c.S c.N A B) = ofJet c A * ofJet c B := rfl
theorem of_jet_neg (A : PTm n) :
    ofJet c (jetScale c.q c.F c.N (pred c.q) A) = -ofJet c A := rfl

variable [ModularCoefficients]

instance jetCommRing : CommRing (Jet c) where
  add_assoc a b d := congrArg Jet.mk (_root_.add_assoc a.val b.val d.val)
  add_comm a b := congrArg Jet.mk (_root_.add_comm a.val b.val)
  zero_add a := congrArg Jet.mk (_root_.zero_add a.val)
  add_zero a := congrArg Jet.mk (_root_.add_zero a.val)
  neg_add_cancel a := congrArg Jet.mk (_root_.neg_add_cancel a.val)
  mul_assoc a b d := by
    induction a using jet_ind c
    induction b using jet_ind c
    induction d using jet_ind c
    exact of_jet_congr c (jet_mul_assoc _ _ _ _ _ _ _ _ c.hq c.hF c.hR)
  mul_comm a b := by
    induction a using jet_ind c
    induction b using jet_ind c
    exact of_jet_congr c (jet_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)
  one_mul a := by
    induction a using jet_ind c
    refine Eq.trans ?_ (of_jet_reduced c _)
    exact of_jet_congr c (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c))
  mul_one a := by
    induction a using jet_ind c
    refine Eq.trans ?_ (of_jet_reduced c _)
    exact of_jet_congr c ((jet_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)))
  zero_mul a := by
    induction a using jet_ind c
    exact of_jet_congr c ((jet_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans (jet_mul_zero _ _ _ _ _ _))
  mul_zero a := by
    induction a using jet_ind c
    exact of_jet_congr c (jet_mul_zero _ _ _ _ _ _)
  left_distrib a b d := by
    induction a using jet_ind c
    induction b using jet_ind c
    induction d using jet_ind c
    exact of_jet_congr c (jet_mul_add _ _ _ _ _ _ _ _ (table_modulus_pos c))
  right_distrib a b d := by
    induction a using jet_ind c
    induction b using jet_ind c
    induction d using jet_ind c
    exact of_jet_congr c (jet_add_mul _ _ _ _ _ _ _ _ (table_modulus_pos c))
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

#print axioms reduce_jet_mul
#print axioms of_jet_eq
#print axioms of_jet_congr
#print axioms of_jet_exact
#print axioms of_jet_reduced
#print axioms jet_ind
#print axioms of_jet_zero
#print axioms of_jet_one
#print axioms of_jet_add
#print axioms of_jet_mul
#print axioms of_jet_neg
#print axioms jetCommRing

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
