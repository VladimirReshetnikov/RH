import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFullPrime

/-! Extend the power-basis pattern to all residues modulo pt.
Its leading t(p−1) square agrees with the original prime-power
form. The extension permits taking products before restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborKronecker (kron subst_kron dyadic subst_dyadic dyadicFrame subst_dyadicFrame
  dyadic_integral dyadic_gram factor integers outer inner)
open SpreadNeighborIntegral (integral)

def periodic (p t : PTm n) := kron (complete p) (dyadic t) p t p t

def periodicFrame (p t : PTm n) :=
  kron (incidence p) (dyadicFrame t) (succ p*p) (t*t) p t

def periodicRows (p t : PTm n) := t*t*(succ p*p)

ipra_subst periodic [subst_kron,subst_complete,subst_dyadic]
ipra_subst periodicFrame [subst_kron,subst_incidence,subst_dyadicFrame]
ipra_subst periodicRows

theorem periodic_integral (p : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] integral (periodic p t) (t*p) :=
  integers ht (complete_integral _) (dyadic_integral _)

theorem periodic_gram (p : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] same (periodic p t) (gram (periodicFrame p t) (periodicRows p t) (t*p)) (t*p) (t*p) :=
  factor ht (complete_gram _) (dyadic_gram _)

theorem periodic_at (ht : Γ ⊢[PRAAx] le one t) (hi : Γ ⊢[PRAAx] lt i (t*p))
    (hj : Γ ⊢[PRAAx] lt j (t*p)) :
    Γ ⊢[PRAAx] cell (periodic p t) i j ≐
      signed (p*t*eqb i j) (t*eqb (rem i t) (rem j t)) := by
  refine (SpreadNeighborKronecker.read _ _ hi hj).eqTrans
    ((qmul_congr (complete_at (outer ht hi) (outer ht hj)) (dyadic_entry ht i j)).eqTrans
      ((signed_mul _ _ _ _).eqTrans ?_))
  exact signed_congr (by ipra_lc 𝔞 p*𝔞 t*natEq (digit_delta i j ht))

theorem agrees (ht : Γ ⊢[PRAAx] le one t) (m : PTm n) :
    Γ ⊢[PRAAx] same (powerForm m t) (periodic (succ m) t) (t*m) (t*m) := by
  ipra_enter [hi,hj] with [ht] using [subst_cell,subst_powerForm,subst_periodic]
  exact (power_at ht hi hj).eqTrans
    (periodic_at ht (lt_of_lt_of_le hi (mul_le_mul_left _ (le_succ_self _))) (lt_of_lt_of_le hj (mul_le_mul_left _ (le_succ_self _)))).eqSymm

#print axioms periodic_at
#print axioms periodic_gram
#print axioms agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
