import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueCorrelation

/-! # Residue correlations as constant coefficients

At output zero convolution reads the second factor at the opposite index.
Conjugating that factor recovers the ordinary dot product, including for
inputs whose coefficients are not yet normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation
  (correlation correlation_at entries grid params subst_params)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open CyclicRing (times)
open GaussianRationalFubini (rowBody)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply)
open RationalDivision (multiply_recode_right)
open RationalFiniteSum (sum)
open private cyclicConvRationalBody cyclicConvRationalBody_at from
  IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem cyclic_product_zero_of_entries (f : PTm 2) (W Y x : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        multiply (entry (Syn.shift W) (var 0)) (entry (Syn.shift Y) (var 0)))) :
    Γ ⊢[PRAAx] sum f N x ≐ entry (times N (cyclicConjugate N W) Y) zero := by
  refine ipra_chain [?_, ← cyclic_product_at_conv N Y (cyclicConjugate N W) zero hn,
    entry_congr (cyclic_product_comm N Y (cyclicConjugate N W)) (.eqRefl zero)]
  unfold cyclicConvRational
  refine RationalKernel.sum_eq f cyclicConvRationalBody N x _ ?_
  ipra_bind j hj shifting [N,W,Y] using [subst_pairT,subst_cyclicConjugate]
  have e := (cyclic_conjugate_at N' (cyclicConjugate N' W') j hj).eqSymm.eqTrans
    (cyclic_conjugate_involutive_at N' W' j hj)
  exact ipra_chain [terms.allOpen.wk.impE hj, multiply_commutative _ _,
    ← multiply_recode_right _ _, multiply_congr (.eqRefl _) e.eqSymm,
    multiply_recode_right _ _, ← cyclicConvRationalBody_at N' zero Y' (cyclicConjugate N' W') j]

/-- The multiplier may be a nonunit. Only reading the dilated vector is needed. -/
theorem correlation_eq_product (W V u : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] correlation N W V u ≐
      entry (times N (cyclicConjugate N W) (dilate N u V)) zero := by
  refine cyclic_product_zero_of_entries (rowBody (grid entries)) W (dilate N u V)
    (pairT u (params N V W)) (le_trans Common.one_le_two hn) ?_
  ipra_bind j hj shifting [N,W,V,u] using [subst_pairT,subst_params,subst_dilate]
  rw [← GaussianRationalFubini.row_body_at]
  exact (correlation_at N' W' V' u' j).eqTrans
    (multiply_congr (.eqRefl _) (dilate_at u' V' hj).eqSymm)

#print axioms cyclic_product_zero_of_entries
#print axioms correlation_eq_product

end LeanProofs.IPRA.Algebra.FiniteAlgebra
