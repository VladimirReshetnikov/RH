import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNumeratorReading

/-! Read a Gaussian rational with a common denominator, add readings and
multiply by an integer. The natural representative of the signed integer
x modulo D is x⁺ + (D−1)x⁻. It need not lie below D. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScalar

open_ipra
open LeanProofs.IPRA.Analysis
open RationalIntegerNormalization (normalize_integer normalize_preserves_value)
open RationalGaussianEmbedding (native embed_congr embed_canonical embed_from_representation)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianRationalHorner (qmul qadd qzero represents represents_congr canonical canonical_unique
  qmul_canonical qadd_canonical ofGaussian_canonical qmul_represents qadd_represents zero_represents)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right
  qadd_recode_left qadd_recode_right)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_mul im_mul re_zero im_zero)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open SourceCoefficientReductionSignedScalar (signed signed_canonical)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg subst_integerPos subst_integerNeg
  integer_parts_of_reading)
open SpreadNeighborNumerator (reads)
open SpreadNeighborIntegral (integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def plus (x : PTm n) := integerPos x
def minus (x : PTm n) := integerNeg x
def residue (x D : PTm n) := plus x + pred D*minus x

ipra_subst plus [subst_integerPos]
ipra_subst minus [subst_integerNeg]
ipra_subst residue [subst_plus,subst_minus]

variable {q x a b c d D r s : PTm n}

theorem parts_of_reading (e : Γ ⊢[PRAAx] recode q ≐ signed a b) :
    Γ ⊢[PRAAx] (plus q ≐ monus a b) ⋏ (minus q ≐ monus b a) :=
  integer_parts_of_reading q a b e

theorem nat_residue (a D : PTm n) : Γ ⊢[PRAAx] residue (signed a zero) D ≐ a := by
  have parts := parts_of_reading (recode_eq (Γ := Γ) _ (signed_canonical a zero))
  unfold residue
  ipra_rw* [parts.andE₁,parts.andE₂,monus_zero,zero_monus,mul_zero,add_zero]

theorem scalar (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] reads q D a b r) :
    Γ ⊢[PRAAx] represents (recode q) (native ⟨a,b⟩) D :=
  represents_congr h.andE₁.eqSymm (equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ hD))

theorem read (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] represents q (native ⟨a,b⟩) D)
    (m : Γ ⊢[PRAAx] rem a D ≐ rem (b+r) D) :
    Γ ⊢[PRAAx] reads q D a b r :=
  .andI ((recode_eq _ hc).eqTrans (canonical_unique _ _ _ _ hc (embed_canonical _) hD h
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ hD)))) m

theorem zero_read (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] reads qzero D zero zero zero := by
  refine read hD (ofGaussian_canonical _ _ (le_refl _)) ?_ (by ipra_rw [zero_add])
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (zero_represents _)
  apply equal_of_values <;> simp only [native,re_zero,im_zero,eval_re_code,eval_im_code] <;>
    simp [ZT.toZ,ZT.ofNat]

theorem add (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] reads q D a b r)
    (g : Γ ⊢[PRAAx] reads x D c d s) :
    Γ ⊢[PRAAx] reads (qadd q x) D (a+c) (b+d) (r+s) := by
  refine read hD (qadd_canonical _ _) ?_ ?_
  · refine represents_congr ((qadd_recode_left _ _).eqTrans (qadd_recode_right _ _)) ?_ (.eqRefl _)
      (qadd_represents _ _ _ _ _ hD (scalar hD h) (scalar hD g))
    apply equal_of_values <;> simp only [native,re_add,im_add,eval_re_code,eval_im_code,
      ZT.toZ_ofNat,IPRA.Q.mk_zero,map_zero] <;> simp [ZT.toZ]
    ring
  · refine (rem_add_congr (Common.pos_of_one_le hD) h.andE₂ g.andE₂).eqTrans
      (congrAp2 remF ?_ (.eqRefl _))
    ipra_ring

theorem action (hD : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] rem a D ≐ rem (b+r) D) (c d : PTm n) :
    Γ ⊢[PRAAx] rem (a*c+b*d) D ≐ rem (a*d+b*c+r*(c+pred D*d)) D := by
  have pos := Common.pos_of_one_le hD
  refine (rem_add_congr pos (rem_mul_congr pos e (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (rem_add_mul' (q := r*d) pos).eqSymm.eqTrans ?_
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_congr pos
    (rem_add_congr pos (rem_mul_congr pos e.eqSymm (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem integer_value (hi : Γ ⊢[PRAAx] integer x) :
    Γ ⊢[PRAAx] represents (recode x) (native ⟨plus x,minus x⟩) one := by
  have e := normalize_integer (Γ := Γ) (⟨plus x,minus x⟩ : ZT n) (⟨plus x,minus x⟩ : ZT n)
    one (le_refl _) (ZT.derive (by simp [ZT.toZ_mul,ZT.toZ_ofNat]))
  exact represents_congr ((embed_congr e).eqTrans hi.eqSymm) (equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ (le_refl _)))

theorem product (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] reads q D a b r)
    (hi : Γ ⊢[PRAAx] integer x) :
    Γ ⊢[PRAAx] reads (qmul q x) D (a*plus x+b*minus x) (a*minus x+b*plus x) (r*residue x D) := by
  refine read hD (qmul_canonical _ _) ?_ (action hD h.andE₂ _ _)
  refine represents_congr ((qmul_recode_left _ _).eqTrans (qmul_recode_right _ _)) ?_ (Common.mul_one_right D)
    (qmul_represents _ _ _ _ _ _ hD (le_refl one) (scalar hD h) (integer_value hi))
  apply equal_of_values <;> simp only [native,re_mul,im_mul,eval_re_code,eval_im_code,
    ZT.toZ_ofNat,IPRA.Q.mk_zero,map_zero] <;> simp [ZT.toZ]
  ring

#print axioms nat_residue
#print axioms product
#print axioms add
#print axioms zero_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScalar
