import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerReading
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedProducts
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! # Integer cells in Gaussian rational arithmetic

An integer cell is the canonical embedding of its real component, with
denominator one. Its signed value is available before choosing a matrix
or a determinant in which the cell occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegerReading
  (integral integral_add integral_mul integral_negative integral_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
  (signed signed_congr signed_zero signed_one signed_mul code_denominator recode_code)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open GaussianNaturalMultiples (signed_natural)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr qadd_canonical qmul_canonical represents represents_congr)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianRootAlgebra (equal_refl)
open GaussianSignedProducts (signed_balance)
open RationalGaussianEmbedding
  (native embed scalarZero subst_embed embed_congr embed_canonical)
open RationalIntegerNormalization (integerCode normalize_integer)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isIntCell (q : PTm n) : Fm PTm n :=
  (denominatorOf (fstT q) ≐ one) ⋏ (q ≐ embed (fstT q))

ipra_subst isIntCell [subst_denominatorOf, subst_fstT, one, subst_embed]

theorem isIntCell_congr {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r) (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] isIntCell r := by
  ipra_rw [← h] using [subst_isIntCell]
  exact hq

theorem denominatorOf_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] denominatorOf a ≐ denominatorOf b := congrSucc (congrSnd h)

theorem embed_signed_of_den_one {d : PTm n} (hd : Γ ⊢[PRAAx] denominatorOf d ≐ one) :
    Γ ⊢[PRAAx] embed d ≐ signed (numeratorOf d).pos (numeratorOf d).neg := by
  have h : Γ ⊢[PRAAx] RationalArithmetic.recode d ≐ integerCode (numeratorOf d) :=
    normalize_integer (numeratorOf d) (numeratorOf d) _ (RationalNormalForm.denominator_positive d)
      (ZT.derive (by simp [natEq hd]))
  exact congrPairT (h.eqTrans (recode_code _).eqSymm) (.eqRefl scalarZero)

theorem isIntCell_signed (a b : PTm n) : Γ ⊢[PRAAx] isIntCell (signed a b) := by
  let z : ZT n := ⟨a, b⟩
  have hFst : Γ ⊢[PRAAx] fstT (signed a b) ≐ integerCode z :=
    (fst_pair _ _).eqTrans (recode_code z)
  have hDen : Γ ⊢[PRAAx] denominatorOf (fstT (signed a b)) ≐ one :=
    (denominatorOf_congr hFst).eqTrans (code_denominator z)
  have hEmb : Γ ⊢[PRAAx] embed (fstT (signed a b)) ≐ signed a b := embed_congr hFst
  exact .andI hDen hEmb.eqSymm

theorem isIntCell_embed {d : PTm n} (hd : Γ ⊢[PRAAx] denominatorOf d ≐ one) :
    Γ ⊢[PRAAx] isIntCell (embed d) :=
  isIntCell_congr (embed_signed_of_den_one hd).eqSymm (isIntCell_signed _ _)

theorem eq_signed_of_isIntCell {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] q ≐ signed (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg :=
  hq.andE₂.eqTrans (embed_signed_of_den_one hq.andE₁)

theorem canonical_of_isIntCell {q : PTm n} (h : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] canonical q :=
  canonical_congr h.andE₂ (embed_canonical _)

/-- An integer reading concerns the canonical recoding of the input.
Its two integer parts are exactly the numerator parts of that recoding. -/
theorem integral_iff_isIntCell_recode (q : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (integral q) (isIntCell (recode q)) :=
  .andI (.impI (isIntCell_congr (Prf.hyp0 : integral q :: Γ ⊢[PRAAx] integral q).eqSymm (isIntCell_signed _ _)))
    (.impI (eq_signed_of_isIntCell (q := recode q) Prf.hyp0))

theorem integral_of_isIntCell {q : PTm n} (h : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] integral q :=
  (integral_iff_isIntCell_recode q).iffMpr
    (isIntCell_congr (recode_eq q (canonical_of_isIntCell h)).eqSymm h)

theorem isIntCell_of_integral {q : PTm n} (hc : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] integral q) : Γ ⊢[PRAAx] isIntCell q :=
  isIntCell_congr (recode_eq q hc) ((integral_iff_isIntCell_recode q).iffMp h)

theorem isIntCell_represents_native {q : PTm n}
    (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] represents q (native (numeratorOf (fstT q))) one :=
  represents_congr hq.andE₂.eqSymm (equal_refl _) hq.andE₁ (RationalGaussianEmbedding.embed_represents (fstT q))

theorem isIntCell_point {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] point q ≐ q :=
  (point_congr hq.andE₂).eqTrans ((point_embed (fstT q)).eqTrans hq.andE₂.eqSymm)

theorem isIntCell_natural (a : PTm n) : Γ ⊢[PRAAx] isIntCell (naturalPoint a) :=
  isIntCell_congr (signed_natural a) (isIntCell_signed a zero)

theorem isIntCell_qzero : Γ ⊢[PRAAx] isIntCell (qzero : PTm n) :=
  isIntCell_congr signed_zero (isIntCell_signed zero zero)

theorem isIntCell_qone : Γ ⊢[PRAAx] isIntCell (qone : PTm n) :=
  isIntCell_congr signed_one (isIntCell_signed one zero)

theorem isIntCell_qnegative {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] isIntCell (qnegative q) :=
  isIntCell_of_integral (qnegative_canonical q) (integral_negative q (integral_of_isIntCell hq))

theorem integral_qnegative {q : PTm n} (h : Γ ⊢[PRAAx] integral q) :
    Γ ⊢[PRAAx] integral (qnegative q) :=
  integral_negative q h

theorem isIntCell_qadd {q r : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r) : Γ ⊢[PRAAx] isIntCell (qadd q r) :=
  isIntCell_of_integral (qadd_canonical q r)
    (integral_add q r (integral_of_isIntCell hq) (integral_of_isIntCell hr))

theorem isIntCell_qmul {q r : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r) : Γ ⊢[PRAAx] isIntCell (qmul q r) :=
  isIntCell_of_integral (qmul_canonical q r)
    (integral_mul q r (integral_of_isIntCell hq) (integral_of_isIntCell hr))

theorem isIntCell_sum (f : PTm 2) (m x : PTm n)
    (hf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ isIntCell (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] isIntCell (GaussianRationalFiniteSum.sum f m x) := by
  refine isIntCell_of_integral (sum_canonical f m x) (integral_sum f m x (.allI (.impI ?_)))
  exact integral_of_isIntCell (.impE hf.allOpen.wk Prf.hyp0)

theorem isIntCell_mul_eq_naturalPoint {q r m : PTm n}
    (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r)
    (hm : Γ ⊢[PRAAx] qmul q r ≐ naturalPoint m) :
    Γ ⊢[PRAAx] zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT r)) ≐ m := by
  let a := numeratorOf (fstT q)
  let b := numeratorOf (fstT r)
  have h : Γ ⊢[PRAAx] ZT.eq (a*b) (ZT.ofNat m) :=
    signed_balance ((signed_mul a.pos a.neg b.pos b.neg).eqSymm.eqTrans
      ((qmul_congr (eq_signed_of_isIntCell hq) (eq_signed_of_isIntCell hr)).eqSymm.eqTrans
        (hm.eqTrans (signed_natural m).eqSymm)))
  exact ((zabs_mul a b).eqSymm.eqTrans (zabs_congr (ZT.toZ_eq h))).eqTrans (zabs_ofNat m)

def natVal (q : PTm n) : PTm n :=
  monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg

ipra_subst natVal [numeratorOf, ZT.subst, subst_fstT, PTm.subst_monus]

theorem isIntCell_nonneg_signed {q : PTm n}
    (hi : Γ ⊢[PRAAx] isIntCell q) (hp : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] q ≐ signed (natVal q) zero :=
  (eq_signed_of_isIntCell hi).eqTrans
    (signed_congr ((add_zero _).eqTrans ((eq_add_of_le hp.andE₂).eqTrans (add_comm _ _))))

theorem intCell_eq_naturalPoint_of_positive {q : PTm n}
    (hi : Γ ⊢[PRAAx] isIntCell q)
    (hp : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] q ≐ naturalPoint (natVal q) :=
  (isIntCell_nonneg_signed hi hp).eqTrans (signed_natural _)

#print axioms integral_iff_isIntCell_recode
#print axioms isIntCell_point
#print axioms isIntCell_represents_native
#print axioms isIntCell_sum
#print axioms isIntCell_mul_eq_naturalPoint
#print axioms intCell_eq_naturalPoint_of_positive

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
