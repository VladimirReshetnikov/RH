import IPRADerivations.Algebra.FiniteSeries.BinomialProduct
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Multiplication of finite divided-power tables

Store derivatives at zero, so the product in row m is the binomial
convolution of the two input tables. Keeping only the first N rows
of an intermediate product suffices for every subsequent row below N. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tableMul (q F R S N A B : PTm n) :=
  sequence (binomialProductBody jetEntry jetEntry) N (productData q F R S A B)
omit [Coefficients] in
ipra_subst tableMul [subst_sequence,subst_productData]

theorem table_mul_at (q F R S N A B m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (tableMul q F R S N A B) m ≐ binomialConvolution jetEntry jetEntry q F R S A B m :=
  (sequence_decode _ hm).eqTrans (binomial_product_at _ _ _ _ _ _ _ _ _)

omit [Coefficients] in
/-- Decoding the intermediate table under a product only needs the
prefix through the requested output order. -/
theorem table_read (f : PTm 2) (N x m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 jetEntry (var 0) (Syn.shift (sequence f N x)) ≐ inst2 f (var 0) (Syn.shift x)) := by
  ipra_enter [hi] with [hm] using [subst_sequence]
  exact (jet_entry _ _).eqTrans (sequence_decode f (lt_of_le_of_lt hi hm))

omit [Coefficients] in
private theorem table_refl (X m : PTm n) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 jetEntry (var 0) (Syn.shift X) ≐ inst2 jetEntry (var 0) (Syn.shift X)) := by
  ipra_enter [_hi]
  exact .eqRefl _

theorem table_mul_comm (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] tableMul q F R S N A B ≐ tableMul q F R S N B A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hm] with [hq,hF] using [subst_productData]
  exact (binomial_product_at _ _ _ _ _ _ _ _ _).eqTrans
    ((binomial_comm _ _ _ _ _ _ _ _ _ hq hF).eqTrans (binomial_product_at _ _ _ _ _ _ _ _ _).eqSymm)

theorem table_mul_congr (q F R S N : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] tableMul q F R S N A B ≐ tableMul q F R S N A' B' := by
  ipra_congr (tableMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,.eqRefl N,hA,hB]

theorem table_mul_assoc (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := tableMul q F R S N
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C) := by
  dsimp only
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hR] using [subst_productData,subst_tableMul,pw]
  ipra_scope m sh Δ shifting [q,F,R,S,N,A,B,C]
  refine (binomial_product_at _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (binomial_product_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine .eqTrans (binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (table_read _ _ _ _ hm) (table_refl _ _)) ?_
  exact (binomial_assoc jetEntry jetEntry jetEntry q' F' R' S' A' B' C' m hq hF hR).eqTrans
    (binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (table_refl _ _) (table_read _ _ _ _ hm)).eqSymm

theorem table_const_mul (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] tableMul q F R S N (jetConst q F N X) A ≐ jetAct q F R S N X A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetConst,subst_jetActData]
  ipra_scope m sh Δ shifting [q,F,R,S,X,A]
  refine (binomial_product_at _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  refine (binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (table_read constantBody _ _ _ hm) (table_refl _ _)).eqTrans ?_
  exact (binomial_constant jetEntry q' F' R' S' A' X' m hq).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _))

#print axioms subst_tableMul
#print axioms table_mul_at
#print axioms table_read
#print axioms table_mul_comm
#print axioms table_mul_congr
#print axioms table_mul_assoc
#print axioms table_const_mul

end LeanProofs.IPRA.Algebra.DividedPowers
