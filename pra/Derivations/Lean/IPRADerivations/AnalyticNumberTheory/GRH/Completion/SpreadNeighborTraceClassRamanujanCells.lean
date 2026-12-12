import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTranslate

/-! All power basis cells, including the upper triangle, have
the arithmetic Ramanujan value at the absolute difference of
their exponents. The multiplier φ(d) is shown to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val le_val_of_dvd)
open SpreadNeighborIdeal (step subst_step)
open SourceCoefficientReductionSignedScalar (signed_congr signed_mul signed_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om sq)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {e d g : PTm n}

open GaussianPolynomialDeterminantTerms (cell)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {j : PTm n}

theorem exchanged_factor (p e i j : PTm n) :
    Γ ⊢[PRAAx] ramanujanFactor p e i j ≐ ramanujanFactor p e j i := by
  unfold ramanujanFactor
  exact signed_congr_parts (congrMul (.eqRefl _) (EulerProduct.eqb_comm' _ _))
    (congrMul (.eqRefl _) (EulerProduct.eqb_comm' _ _))

theorem exchanged_product (q i j : PTm n) :
    Γ ⊢[PRAAx] traceProduct q i j ≐ traceProduct q j i := by
  unfold traceProduct
  ipra_binduct_upto (factorCount q) using [subst_ramanujan,subst_factorCount]
  · exact (ramanujan_zero _ _ _ _ _).eqTrans (ramanujan_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,ht] using [subst_ramanujan,subst_factorCount]
    have hp := (prime_selected ht).andE₁
    exact (ramanujan_succ _ _ _ _ _ _ hp).eqTrans
      ((qmul_congr ih (exchanged_factor _ _ _ _)).eqTrans (ramanujan_succ _ _ _ _ _ _ hp).eqSymm)

theorem lower_product (q : PTm n) (h : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] traceProduct q i j ≐ traceProduct q (monus i j + monus j i) zero := by
  have e := (eq_add_of_le h).eqTrans (add_comm _ _)
  refine Prf.eqTrans ?_ ((translated_product q (monus i j) j).eqTrans ?_)
  · ipra_rw [← e] using [subst_traceProduct]
  · have f := (congrAdd (.eqRefl (monus i j)) h).eqTrans (add_zero _)
    ipra_rw [f] using [subst_traceProduct]

theorem gap_product (q i j : PTm n) :
    Γ ⊢[PRAAx] traceProduct q i j ≐ traceProduct q (monus i j + monus j i) zero := by
  ipra_rcases lt_or_le i j as h | h
  · refine (exchanged_product _ _ _).eqTrans ((lower_product q (le_of_lt h)).eqTrans ?_)
    ipra_rw [add_comm] using [subst_traceProduct]
  exact lower_product q h

theorem ramanujan_cell (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    let d := step (monus i j + monus j i) q
    Γ ⊢[PRAAx] le one (phi d) ⋏
      (qmul (signed (phi d) zero) (cell (form (powerBasis q)) i j) ≐
        signed (phi q * muP (succ q) d) (phi q * muN (succ q) d)) := by
  intro d
  exact .andI (totient_positive d (order_positive _ hq))
    ((qmul_congr (.eqRefl _) ((basis_entry hi hj).eqTrans (gap_product q i j))).eqTrans
      (trace_formula _ hq))

#print axioms ramanujan_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
