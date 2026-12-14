import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Algebra.FiniteSeries.IteratedProducts

/-! # Truncating a row of a rectangular product of finite series -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the combined order reaches the table length then every stored product
coefficient vanishes. -/
theorem jet_vanish_zero_mul (q F R S N A B a b : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b)
    (h : Γ ⊢[PRAAx] le N (a+b)) :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetZero q F N := by
  have vanish := jet_vanish_mul q F R S N A B a b hA hB
  apply sequence_congr_bounded (productBody jetEntry jetEntry) (var 1)
  ipra_enter [hi] with [h,vanish] using [subst_productData,subst_coeffZero,subst_jetVanish,subst_jetMul]
  have e := jet_vanish_at _ _ _ _ _ _ vanish hi (lt_of_lt_of_le hi h)
  exact (sequence_decode _ hi).eqSymm.eqTrans e

def leftData (q F R S N A y : PTm n) := crossData q F R S A y N
omit [Coefficients] in
ipra_subst leftData [subst_crossData]

def leftBody (g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let N := sndT (sndT (var 1))
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) N (fstT c) (inst2 g (var 0) (sndT c))

theorem left_at (g : PTm 2) (q F R S N A y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftBody g) j (leftData q F R S N A y) ≐
      jetMul q F R S N A (inst2 g j y) := by
  ipra_eval [leftBody,leftData,crossData,subst_jetMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT A y) N)
  exact jet_mul_congr _ _ _ _ _ (.eqRefl A) (congrInst2 g (.eqRefl j) data.fstE.sndE)

theorem jet_mul_sum (g : PTm 2) (q F R S N A y t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetSum g q F N t y) ≐
      jetSum (leftBody g) q F N t (leftData q F R S N A y) := by
  refine jet_sum_product _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hj] using [subst_leftData]
  exact (left_at _ _ _ _ _ _ _ _ _).eqSymm

/-- Omit the final i summands when left multiplication kills their contributions. -/
theorem jet_mul_sum_prefix (g : PTm 2) (q F R S N A y t i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ le (monus (Syn.shift t) (Syn.shift i)) (var 0) ⟶
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 g (var 0) (Syn.shift y)) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetSum g q F N t y) ≐
      jetMul q F R S N A (jetSum g q F N (monus t i) y) := by
  refine (jet_mul_sum _ _ _ _ _ _ _ _ _ hq).eqTrans
    (Prf.eqTrans ?_ (jet_mul_sum _ _ _ _ _ _ _ _ _ hq).eqSymm)
  refine jet_sum_extend _ _ _ _ _ _ _ hq (Common.monus_le_self t i) ?_
  ipra_enter [hj,lo] using [subst_leftData]
  exact (left_at _ _ _ _ _ _ _ _ _).eqTrans ((h.allOpen.wk2.impE hj).impE lo)

#print axioms jet_vanish_zero_mul
#print axioms left_at
#print axioms jet_mul_sum
#print axioms jet_mul_sum_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
