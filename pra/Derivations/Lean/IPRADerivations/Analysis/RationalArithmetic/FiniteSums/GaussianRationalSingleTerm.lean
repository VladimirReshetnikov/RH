import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Foundations.BoundedFormulas

/-! # A Gaussian rational sum supported on one index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalSingleTerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero canonical qmul_canonical canonical_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (sum_delta_canonical)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deltaBody" => GaussianRationalMatrixFiniteSums.deltaBody

/-! ## Sums with one term -/

/-- The terms of `f` at the indices `i < q` other than `u` are zero. -/
def othersZero (f : PTm 2) (q u x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ neg (var 0 ≐ Syn.shift u) ⟶ inst2 f (var 0) (Syn.shift x) ≐ qzero)

ipra_subst othersZero [subst_up_shift']

theorem others_zero_at (f : PTm 2) (q u x i : PTm n) (h : Γ ⊢[PRAAx] othersZero f q u x) (hi : Γ ⊢[PRAAx] lt i q)
    (hne : Γ ⊢[PRAAx] neg (i ≐ u)) : Γ ⊢[PRAAx] inst2 f i x ≐ qzero := by
  ipra_elim h at i with [hi, hne] using [othersZero]

private theorem single_term (f : PTm 2) (q u x i : PTm n) (h : Γ ⊢[PRAAx] othersZero f q u x)
    (hi : Γ ⊢[PRAAx] lt i q) (canon : Γ ⊢[PRAAx] canonical (inst2 f u x)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ GaussianRationalHorner.qmul (GaussianRationalFiberVandermonde.delta u i) (inst2 f i x) := by
  ipra_cases eq_or_ne i u as [same, other] with [h, hi, canon]
  · exact ((qmul_congr (delta_equal u i same.eqSymm) (.eqRefl _)).eqTrans
      ((GaussianRationalFiniteProduct.raw_one_left _).eqTrans
        (GaussianTranslatedNonconstant.recode_eq _ (canonical_congr (congrInst2 f same (.eqRefl x)) canon)))).eqSymm
  · exact (others_zero_at f q u x i h hi other).eqTrans
      ((qmul_congr (delta_unequal u i (Order.ne_symm other)) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

/-- A finite sum whose terms other than the term `u` are zero is the term `u`. -/
theorem sum_single (f : PTm 2) (q u x : PTm n) (hu : Γ ⊢[PRAAx] lt u q) (h : Γ ⊢[PRAAx] othersZero f q u x)
    (canon : Γ ⊢[PRAAx] canonical (inst2 f u x)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f q x ≐ inst2 f u x := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f q x ≐
      GaussianRationalFiniteSum.sum (deltaBody f) q (pairT u x) := by
    ipra_qsum_congr [hi] with [h, canon]
    exact single_term f _ _ _ (var 0) h hi canon
  exact terms.eqTrans (sum_delta_canonical f q u x hu canon)

#print axioms sum_single

end LeanProofs.IPRA.Analysis.GaussianRationalSingleTerm
