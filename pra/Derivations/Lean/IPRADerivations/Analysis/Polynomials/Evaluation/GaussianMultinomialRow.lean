import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMultinomialTerm
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalDistributivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! # Summing the last letters of a Gaussian multinomial expansion -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.GaussianMultinomial

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianZeroTail
  (zeroTail sum_without_zero_tail)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
  (monomial subst_monomial)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_add)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_zero embed_add)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qmul_zero_left qadd_congr)
open GaussianRationalDistributivity (qadd_mul)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T t : PTm n}

/-- Collect natural multiplicities before applying a common Gaussian factor. -/
theorem sum_multiplicities (A B : PTm 2) (N x y c : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐
        qmul (embed (natCode (inst2 B (var 0) (Syn.shift y)))) (Syn.shift c))) :
    Γ ⊢[PRAAx] sum A N x ≐ qmul (embed (natCode (ap2 (sumF B) N y))) c := by
  ipra_induct_upto N using [subst_sum,subst_qmul,subst_embed,subst_natCode]
  · refine (GaussianRationalFiniteSum.sum_zero A x).eqTrans (Prf.eqSymm ?_)
    exact (qmul_congr ((embed_congr (natCode_congr (sum_zero B y))).eqTrans embed_zero)
      (.eqRefl _)).eqTrans (qmul_zero_left _)
  · ipra_step [ih,hi] using [subst_sum,subst_qmul,subst_embed,subst_natCode]
    refine (GaussianRationalFiniteSum.sum_succ A _ _).eqTrans
      ((qadd_congr ih (h.allOpen.wk.wk.impE hi)).eqTrans ?_)
    refine (qadd_mul _ _ _).eqSymm.eqTrans (qmul_congr ?_ (.eqRefl _))
    exact (embed_add _ _).eqSymm.eqTrans (embed_congr ((natCode_add _ _).eqTrans
      (natCode_congr (sum_succ' _ _ _).eqSymm)))

theorem row_sum (A : PTm 2) (X N e x : PTm n)
    (room : Γ ⊢[PRAAx] le (succ t) T)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ shifted (Syn.shift X) (Syn.shift T)
        (Syn.shift N) (Syn.shift e) (Syn.shift t) (var 0))) :
    Γ ⊢[PRAAx] sum A N x ≐ term X T N e (succ t) := by
  refine (sum_multiplicities A shiftedBody N x (shiftedData T N e t)
    (monomial X (succ T) N e) ?_).eqTrans
      (qmul_congr (embed_congr (natCode_congr (kernel_step N e room))) (.eqRefl _))
  ipra_enter [hi] using [subst_shiftedData,subst_monomial]
  exact (h.allOpen.wk.impE hi).eqTrans
    (qmul_congr (embed_congr (natCode_congr (shifted_at _ _ _ _ _).eqSymm)) (.eqRefl _))

def params (X T N t : PTm n) := pairT X (pairT T (pairT N t))
def terms : PTm 2 :=
  let y := sndT (var 1)
  term (fstT (var 1)) (fstT y) (fstT (sndT y)) (var 0) (sndT (sndT y))

def expansion (X T N t : PTm n) :=
  sum terms (pw (succ T) N) (params X T N t)

ipra_subst [params,expansion]

theorem terms_at (X T N t e : PTm n) :
    Γ ⊢[PRAAx] inst2 terms e (params X T N t) ≐ term X T N e t := by
  ipra_eval! [terms,params,subst_term]

theorem expansion_zero (X T N : PTm n) :
    Γ ⊢[PRAAx] expansion X T N zero ≐ qone := by
  refine (sum_without_zero_tail terms _ _ _ (pw_one_le (Common.one_le_succ T) N) ?_).eqTrans
    (GaussianRationalFiniteSum.sum_singleton _ _ ((terms_at _ _ _ _ _).eqTrans (term_origin _ _ _)) qone_canonical)
  unfold zeroTail
  ipra_enter [_hi,he] using [subst_params]
  exact (terms_at _ _ _ _ _).eqTrans (term_initial _ _ _ he)

#print axioms sum_multiplicities
#print axioms row_sum
#print axioms subst_params
#print axioms subst_expansion
#print axioms terms_at
#print axioms expansion_zero

end LeanProofs.IPRA.Analysis.GaussianMultinomial
