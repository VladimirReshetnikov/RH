import IPRADerivations.Algebra.DividedPowers.TableRing
import IPRADerivations.Foundations.SequenceEntries

/-! # Restriction of divided-power calculations to a shorter prefix

Taking a class at length N uses only the entries below N.
Thus operations evaluated at any larger length give the same
ring elements as operations evaluated at length N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_prefix (X Y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c.N) ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))) :
    ofTable c X = ofTable c Y := by
  apply (of_table_eq c).2
  unfold reduceTable
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetAct,subst_coeffUnit]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (h.allOpen.wk.impE hi)

theorem of_table_sequence_long (f : PTm 2) (M A : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (sequence f M A) = ofTable c (sequence f c.N A) := by
  apply of_table_prefix
  ipra_enter [hi] with [h] using [subst_sequence]
  exact (sequence_decode f (lt_of_lt_of_le hi h)).eqTrans (sequence_decode f hi).eqSymm

theorem of_table_mul_long (M X Y : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (tableMul c.q c.F c.R c.S M X Y) = ofTable c X * ofTable c Y :=
  (of_table_sequence_long c _ M _ h).trans (of_table_mul c X Y)

theorem of_table_add_long (M X Y : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetAdd c.q c.F M X Y) = ofTable c X + ofTable c Y :=
  (of_table_sequence_long c _ M _ h).trans (of_table_add c X Y)

theorem of_table_neg_long (M X : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetScale c.q c.F M (pred c.q) X) = -ofTable c X :=
  (of_table_sequence_long c _ M _ h).trans (of_table_neg c X)

theorem of_table_const_long (M a : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetConst c.q c.F M a) = ofTable c (jetConst c.q c.F c.N a) :=
  of_table_sequence_long c _ M _ h

#print axioms of_table_prefix
#print axioms of_table_sequence_long
#print axioms of_table_mul_long
#print axioms of_table_add_long
#print axioms of_table_neg_long
#print axioms of_table_const_long

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
