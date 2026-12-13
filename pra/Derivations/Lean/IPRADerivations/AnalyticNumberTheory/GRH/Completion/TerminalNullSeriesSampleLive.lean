import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleScalar

/-! A single nonzero observation ensures the shared column factor
is invertible. An absent record cannot witness a live column. -/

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

theorem sample_numerator_pos (x y z d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] x ≐ multiply y (normalize (ZT.ofNat z) d))
    (nz : Γ ⊢[PRAAx] neg (x ≐ scalarZero)) :
    Γ ⊢[PRAAx] le one z := by
  ipra_cases (zero_or_succ z) as [zero,pos] with [hd,e,nz]
  · ipra_rw [zero] at e using [subst_multiply,subst_normalize,ZT.subst_ofNat]
    refine .botE _ (nz.impE (e.eqTrans (Prf.eqTrans ?_ (multiply_zero_right y))))
    refine multiply_congr (.eqRefl _) ?_
    refine (RationalIntegerNormalization.normalize_integer _ _ _ hd ?_).eqTrans
      RationalGaussianRealPart.scalar_zero_integer.eqSymm
    ipra_lc
  exact Order.zero_lt_of_eq_succ pos

theorem live_inverse (p V D v b x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (shared : Γ ⊢[PRAAx] sharedOrEmpty v b) (e : Γ ⊢[PRAAx] x ≐ powerTerm p V D v)
    (nz : Γ ⊢[PRAAx] neg (x ≐ scalarZero)) :
    Γ ⊢[PRAAx] multiply (inverseFactor p V D b) (blendFactor p V D b) ≐ scalarOne := by
  unfold sharedOrEmpty at shared
  ipra_cases shared as [z,key] with [hp,e,nz]
  · ipra_rw [z] at e using [subst_powerTerm]
    exact .botE _ (nz.impE (e.eqTrans (empty_pack_term _ _ _)))
  have factor : (recordKey v ≐ b) :: Γ ⊢[PRAAx] blendFactor p V D v ≐ blendFactor p V D b := by
    ipra_rw [key.eqSymm] using [subst_blendFactor]
    exact (key_factor _ _ _ _).eqSymm
  have hd := divisor_positive p (powerLength b) hp
  exact sample_inverse _ _ hd
    (sample_numerator_pos _ _ _ _ hd (e.eqTrans (multiply_congr (.eqRefl _) factor)) nz)

#print axioms sample_numerator_pos
#print axioms live_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
