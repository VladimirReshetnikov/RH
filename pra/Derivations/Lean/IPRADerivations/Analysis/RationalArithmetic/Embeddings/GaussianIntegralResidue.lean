import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarResidue

/-! Reduce signed integer sums and products of Gaussian codes
modulo a positive integer without assuming reduced input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralResidue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qmul_canonical qadd_canonical)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_left qadd_recode_right
  qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianTranslatedNonconstant (recode recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_add signed_mul
  signed_canonical)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborNumerator (integer_of_signed)
open SpreadNeighborScalar (plus minus residue subst_residue parts_of_reading)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def holds (q D r : PTm n) :=
  integer q ⋏ (rem (residue q D) D ≐ rem r D)

ipra_subst holds [subst_integer,subst_residue]

variable {a b q D r x s : PTm n}

theorem read (hD : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] recode q ≐ signed a b) :
    Γ ⊢[PRAAx] holds q D (a + pred D*b) := by
  refine .andI (integer_of_signed e) ?_
  have pos := Common.pos_of_one_le hD
  have parts := parts_of_reading e
  unfold residue
  ipra_rw [parts.andE₁,parts.andE₂]
  refine (rem_add_mul' (q := b) pos).eqSymm.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (rem_add_mul' (q := monus b a) pos))
  ipra_rw [pos,pred_succ]
  ipra_lc natEq (monus_max (Γ := Γ) a b)

theorem recoded (h : Γ ⊢[PRAAx] holds q D r) : Γ ⊢[PRAAx] holds (recode q) D r := by
  have e := recode_eq (Γ := Γ) (recode q) (GaussianTranslatedNonconstant.recode_canonical q)
  refine .andI (SourceCoefficientReductionIntegerReading.integral_of_recode e.eqSymm h.andE₁) ?_
  unfold residue plus minus SourceCoefficientReductionIntegerReading.integerPos
    SourceCoefficientReductionIntegerReading.integerNeg
  ipra_rw* [e]
  exact h.andE₂

theorem add (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] holds q D r) (g : Γ ⊢[PRAAx] holds x D s) :
    Γ ⊢[PRAAx] holds (qadd q x) D (r+s) := by
  have e := (qadd_congr h.andE₁ g.andE₁).eqTrans (signed_add _ _ _ _)
  have u := read hD ((recode_eq _ (qadd_canonical _ _)).eqTrans
    (((qadd_recode_left _ _).eqTrans (qadd_recode_right _ _)).eqSymm.eqTrans e))
  refine .andI u.andE₁ (u.andE₂.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (rem_add_congr (Common.pos_of_one_le hD) h.andE₂ g.andE₂)))
  unfold residue plus minus
  ipra_ring

theorem multiply (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] holds q D r) (g : Γ ⊢[PRAAx] holds x D s) :
    Γ ⊢[PRAAx] holds (qmul q x) D (r*s) := by
  have e := (qmul_congr h.andE₁ g.andE₁).eqTrans (signed_mul _ _ _ _)
  have u := read hD ((recode_eq _ (qmul_canonical _ _)).eqTrans
    (((qmul_recode_left _ _).eqTrans (qmul_recode_right _ _)).eqSymm.eqTrans e))
  have pos := Common.pos_of_one_le hD
  refine .andI u.andE₁ (u.andE₂.eqTrans ((rem_add_mul' (q := pred D*minus q*minus x) pos).eqSymm.eqTrans
    ((congrAp2 remF ?_ (.eqRefl _)).eqTrans ((rem_add_mul' (q := minus q*minus x) pos).eqTrans
    (rem_mul_congr pos h.andE₂ g.andE₂)))))
  unfold residue plus minus
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem total (T R : PTm 2) (N x z D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      holds (inst2 T (var 0) (Syn.shift x)) (Syn.shift D) (inst2 R (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] holds (sum T N x) D (ap2 (sumF R) N z) := by
  ipra_induct_upto N (⟨trivial,trivial⟩) using [subst_holds,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero] using [subst_holds]
    have e := (GaussianTranslatedNonconstant.recode_congr (Γ := Γ) signed_zero.eqSymm).eqTrans
      (recode_eq _ (signed_canonical _ _))
    have u := read hd e
    exact .andI u.andE₁ (u.andE₂.eqTrans (congrAp2 remF (zero_add _ |>.eqTrans (mul_zero _)) (.eqRefl _)))
  · ipra_step [ih,hj] with [hd] using [subst_holds,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ'] using [subst_holds]
    exact add hd ih (h.allOpen.wk2.impE hj)

#print axioms recoded
#print axioms multiply
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralResidue
