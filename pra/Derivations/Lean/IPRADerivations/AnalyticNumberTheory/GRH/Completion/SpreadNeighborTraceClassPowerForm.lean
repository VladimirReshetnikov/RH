import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPrimeForm

/-! The power-basis pattern at p^(e+1) is (pI−J) ⊗ tI where
t=p^e. The low digit is the residue modulo t. This formula and
the two metric requirements hold for arbitrary m=p−1 and t>0. -/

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

def powerForm (m t : PTm n) := kron (primeForm m) (dyadic t) m t m t

def powerFrame (m t : PTm n) :=
  kron (incidence m) (dyadicFrame t) (succ m*succ m) (t*t) m t

def powerRows (m t : PTm n) := t*t*(succ m*succ m)

ipra_subst powerForm [subst_kron,subst_primeForm,subst_dyadic]
ipra_subst powerFrame [subst_kron,subst_incidence,subst_dyadicFrame]
ipra_subst powerRows

theorem power_integral (m : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] integral (powerForm m t) (t*m) :=
  integers ht (prime_integral _) (dyadic_integral _)

theorem power_gram (m : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] same (powerForm m t) (gram (powerFrame m t) (powerRows m t) (t*m)) (t*m) (t*m) :=
  factor ht (prime_gram _) (dyadic_gram _)

theorem digit_delta (i j : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] eqb (quo i t) (quo j t)*eqb (rem i t) (rem j t) ≐ eqb i j := by
  ipra_rcases eq_or_ne i j as e | e with [ht]
  · ipra_rw [e,eqb_of_eq (.eqRefl (quo j t)),eqb_of_eq (.eqRefl (rem j t)),eqb_of_eq (.eqRefl j)]
    ipra_ring
  ipra_rw [eqb_of_ne e]
  ipra_rcases eq_or_ne (quo i t) (quo j t) as a | a with [e,ht]
  · have d := Common.pos_of_one_le ht
    have g : _ ⊢[PRAAx] neg (rem i t ≐ rem j t) :=
      .impI (e.wk.impE ((div_mod_at d.wk).andE₁.eqTrans
        ((congrAdd (congrMul (.eqRefl _) a.wk) Prf.hyp0).eqTrans (div_mod_at d.wk).andE₁.eqSymm)))
    ipra_rw [eqb_of_ne g]
    ipra_ring
  · ipra_rw [eqb_of_ne a]
    ipra_ring

theorem dyadic_entry (ht : Γ ⊢[PRAAx] le one t) (i j : PTm n) :
    Γ ⊢[PRAAx] cell (dyadic t) (rem i t) (rem j t) ≐
      signed (t*eqb (rem i t) (rem j t)) zero := by
  refine (SpreadNeighborKronecker.diagonal (inner i ht) (inner j ht)).eqTrans ?_
  ipra_rcases eq_or_ne (rem i t) (rem j t) as e | e
  · ipra_rw [sel_one (eqb_of_eq e),eqb_of_eq e,Common.mul_one_right] using [subst_signed]
    exact SpreadNeighborCoefficientCount.natural_signed _
  · ipra_rw [sel_zero (eqb_of_ne e),eqb_of_ne e,mul_zero] using [subst_signed]
    exact signed_zero.eqSymm

theorem power_at (ht : Γ ⊢[PRAAx] le one t) (hi : Γ ⊢[PRAAx] lt i (t*m))
    (hj : Γ ⊢[PRAAx] lt j (t*m)) :
    Γ ⊢[PRAAx] cell (powerForm m t) i j ≐
      signed (succ m*t*eqb i j) (t*eqb (rem i t) (rem j t)) := by
  refine (SpreadNeighborKronecker.read _ _ hi hj).eqTrans
    ((qmul_congr (prime_at (outer ht hi) (outer ht hj)) (dyadic_entry ht i j)).eqTrans
      ((signed_mul _ _ _ _).eqTrans ?_))
  exact signed_congr (by ipra_lc 𝔞 (succ m)*𝔞 t*natEq (digit_delta i j ht))

#print axioms power_integral
#print axioms power_gram
#print axioms power_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
