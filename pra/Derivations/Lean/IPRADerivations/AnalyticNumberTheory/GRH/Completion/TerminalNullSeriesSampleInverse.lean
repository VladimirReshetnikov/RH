import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleQuotient

/-! Recover a scalar from a nonzero cell using the inverse of its
natural-number fraction. The numerator must be positive in this case. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed wellFormed subst_wellFormed)
open RationalRepresentations (represents_multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalAlgebra (multiply_associative)
open TerminalJetExponential (divisor divisor_positive subst_divisor)
open RationalArithmetic (multiply_guard)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_inverse (z d : PTm n) (hz : Γ ⊢[PRAAx] le one z) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] multiply (normalize (ZT.ofNat z) d) (normalize (ZT.ofNat d) z) ≐ scalarOne := by
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hd)
      (normalize_preserves_value _ _ hz)) (normalize_preserves_value _ _ (le_refl one))
    (Common.one_le_mul _ _ hd hz) (le_refl one) ?_
  ipra_lc

theorem sample_cancel (x y z d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hy : Γ ⊢[PRAAx] wellFormed y)
    (e : Γ ⊢[PRAAx] x ≐ multiply y (normalize (ZT.ofNat z) d))
    (nz : Γ ⊢[PRAAx] neg (x ≐ scalarZero)) :
    Γ ⊢[PRAAx] y ≐ multiply x (normalize (ZT.ofNat d) z) := by
  ipra_cases (zero_or_succ z) as [zero,pos] with [hd,hy,e,nz]
  · ipra_rw [zero] at e using [subst_multiply,subst_normalize,ZT.subst_ofNat]
    refine .botE _ (nz.impE (e.eqTrans (Prf.eqTrans ?_ (multiply_zero_right y))))
    refine multiply_congr (.eqRefl _) ?_
    refine (RationalIntegerNormalization.normalize_integer _ _ _ hd ?_).eqTrans
      RationalGaussianRealPart.scalar_zero_integer.eqSymm
    ipra_lc
  have inv := sample_inverse z d (Order.zero_lt_of_eq_succ pos) hd
  exact (RationalSumConstants.multiply_one_right y hy).eqSymm.eqTrans
    ((multiply_congr (.eqRefl _) inv.eqSymm).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr e.eqSymm (.eqRefl _))))

#print axioms sample_inverse
#print axioms sample_cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
