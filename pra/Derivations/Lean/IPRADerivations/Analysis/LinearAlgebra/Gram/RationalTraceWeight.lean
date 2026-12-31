import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # Trace of the Gram matrix of a tensor order

A cyclotomic factor of dimension h contributes h². The quadratic
factor with generator satisfying ω² = ω − c contributes 2 + 2c.
Tensoring multiplies these contributions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalDeterminantOrder (border_diag_at)
open RationalDivision (subtract_congr subtract_after_add)
open RationalKroneckerProduct (matTrace_matKron)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_eq_sum)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalSignedInteger (natCode subst_natCode natCode_multiply natCode_add)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalSumConstants (constantBody term_constant sum_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalCyclotomic

theorem gram_diagonal {s h m i : PTm n}
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis h s) (conjugation h s) h) i i ≐ natCode h := by
  have r := (div_mod_at (x := i) (Common.pos_of_one_le hs)).andE₂
  refine (gram_entry hs hm hi hi).eqTrans ((subtract_congr
    ((border_diag_at _ hi).eqTrans (natCode_add h s).eqSymm) (border_diag_at _ r)).eqTrans ?_)
  exact (subtract_after_add _ _).eqTrans (normalize_fixed_point _
    (normalize_well_formed (ZT.ofNat h) one (le_refl one)))

#print axioms gram_diagonal

end RationalCyclotomic

namespace RationalMetricGraph.TraceOrder

def weight (A : TraceOrder n) := matTrace (basisTraceGram A.E A.C A.dim) A.dim

theorem tensor_weight (A B : TraceOrder n) {a b : PTm n}
    (ha : Γ ⊢[PRAAx] A.weight ≐ natCode a) (hb : Γ ⊢[PRAAx] B.weight ≐ natCode b) :
    Γ ⊢[PRAAx] (A.tensor B).weight ≐ natCode (a*b) :=
  (matTrace_congr_matEq (tensor_gram A.E B.E A.C B.C A.dim B.dim)).eqTrans
    ((matTrace_matKron _ _ _ _).eqTrans ((multiply_congr ha hb).eqTrans (natCode_multiply a b)))

theorem quadratic_weight (c d : PTm n) :
    Γ ⊢[PRAAx] (RationalQuadratic.certificate c d).weight ≐ natCode (two+two*c) :=
  (matTrace_congr_matEq (RationalQuadratic.trace_metric c)).eqTrans
    ((RationalQuadratic.trace_square _ _ _ _).eqTrans (natCode_add _ _))

private theorem trace_square_of_diagonal (A h : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      natCode (Syn.shift h) ≐ cell (Syn.shift A) (var 0) (var 0))) :
    Γ ⊢[PRAAx] matTrace A h ≐ natCode (h*h) := by
  have wf := normalize_well_formed (Γ := Γ) (ZT.ofNat h) one (le_refl one)
  refine (matTrace_eq_sum A h constantBody (natCode h) ?_).eqTrans
    ((sum_constant h _ wf).eqTrans (natCode_multiply h h))
  simpa only [term_constant,Syn.shift,subst_natCode] using rows

theorem binary_weight (a : PTm n) :
    let h := pw two (succ a)
    Γ ⊢[PRAAx] (binary a).weight ≐ natCode (h*h) := by
  intro h
  refine trace_square_of_diagonal (basisTraceGram (RationalNegacyclic.basis h)
    (RationalNegacyclic.conjugation h) h) h ?_
  ipra_enter [hi] using [subst_basisTraceGram,RationalNegacyclic.subst_basis,
    RationalNegacyclic.subst_conjugation]
  exact (RationalNegacyclic.gram_diagonal hi).eqSymm

theorem cyclotomic_weight (p m s : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] (cyclotomic p m s).weight ≐ natCode (m*s*(m*s)) := by
  refine trace_square_of_diagonal (basisTraceGram (RationalCyclotomic.basis (m*s) s)
    (RationalCyclotomic.conjugation (m*s) s) (m*s)) (m*s) ?_
  ipra_enter [hi] with [hs] using [subst_basisTraceGram,RationalCyclotomic.subst_basis,
    RationalCyclotomic.subst_conjugation]
  exact (RationalCyclotomic.gram_diagonal hs (mul_comm _ _) hi).eqSymm

#print axioms tensor_weight
#print axioms quadratic_weight
#print axioms binary_weight
#print axioms cyclotomic_weight

end RationalMetricGraph.TraceOrder

end LeanProofs.IPRA.Analysis
