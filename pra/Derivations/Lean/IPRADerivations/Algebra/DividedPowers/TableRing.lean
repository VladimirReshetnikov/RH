import IPRADerivations.Algebra.DividedPowers.TableZero
import IPRADerivations.Algebra.DividedPowers.TableQuotient

/-! # The commutative ring of truncated divided-power tables

The precision and coefficient parameters are iPRA terms. The ring
laws follow from the table derivations in the given context. Equality
in the ring returns a derivation via of_table_eq or of_table_exact. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem of_table_zero : ofTable c (jetZero c.q c.F c.N) = 0 := rfl
theorem of_table_one : ofTable c (jetUnit c.q c.F c.R c.S c.N) = 1 := rfl
theorem of_table_add (A B : PTm n) :
    ofTable c (jetAdd c.q c.F c.N A B) = ofTable c A + ofTable c B := rfl
theorem of_table_mul (A B : PTm n) :
    ofTable c (tableMul c.q c.F c.R c.S c.N A B) = ofTable c A * ofTable c B := rfl
theorem of_table_neg (A : PTm n) :
    ofTable c (jetScale c.q c.F c.N (pred c.q) A) = -ofTable c A := rfl

theorem of_table_reduced (A : PTm n) : ofTable c (reduceTable c A) = ofTable c A :=
  (of_table_eq c).2 (reduce_table_twice c _)

variable [ModularCoefficients]

instance tableCommRing : CommRing (Carrier c) where
  add_assoc a b d := by
    induction a using table_ind c
    induction b using table_ind c
    induction d using table_ind c
    exact of_table_congr c (jet_add_assoc _ _ _ _ _ _ (table_modulus_pos c))
  add_comm a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_congr c (jet_add_comm _ _ _ _ _)
  zero_add a := by
    induction a using table_ind c
    rename_i A
    rw [← of_table_reduced c A]
    exact of_table_congr c (jet_zero_add_act _ _ _ _ _ _ _ (table_modulus_pos c))
  add_zero a := by
    induction a using table_ind c
    rename_i A
    rw [← of_table_reduced c A]
    exact of_table_congr c ((jet_add_comm _ _ _ _ _).eqTrans (jet_zero_add_act _ _ _ _ _ _ _ (table_modulus_pos c)))
  neg_add_cancel a := by
    induction a using table_ind c
    rename_i A
    rw [← of_table_reduced c A]
    exact of_table_congr c (jet_neg_add_act _ _ _ _ _ _ _ (table_modulus_pos c))
  mul_assoc a b d := by
    induction a using table_ind c
    induction b using table_ind c
    induction d using table_ind c
    exact of_table_congr c (table_mul_assoc _ _ _ _ _ _ _ _ c.hq c.hF c.hR)
  mul_comm a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_congr c (table_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)
  one_mul a := by
    induction a using table_ind c
    rename_i A
    refine Eq.trans ?_ (of_table_reduced c A)
    exact of_table_congr c (table_const_mul _ _ _ _ _ _ _ (table_modulus_pos c))
  mul_one a := by
    induction a using table_ind c
    rename_i A
    refine Eq.trans ?_ (of_table_reduced c A)
    exact of_table_congr c ((table_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (table_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)))
  zero_mul a := by
    induction a using table_ind c
    exact of_table_congr c (table_zero_mul _ _ _ _ _ _)
  mul_zero a := by
    induction a using table_ind c
    exact of_table_congr c ((table_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans (table_zero_mul _ _ _ _ _ _))
  left_distrib a b d := by
    induction a using table_ind c
    induction b using table_ind c
    induction d using table_ind c
    exact of_table_congr c (table_mul_add _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)
  right_distrib a b d := by
    induction a using table_ind c
    induction b using table_ind c
    induction d using table_ind c
    exact of_table_congr c (table_add_mul _ _ _ _ _ _ _ _ (table_modulus_pos c))
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

#print axioms tableCommRing

#print axioms of_table_zero
#print axioms of_table_one
#print axioms of_table_add
#print axioms of_table_mul
#print axioms of_table_neg
#print axioms of_table_reduced

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
