import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujanStep

/-! The trace product at k is μ(d)φ(q)/φ(d), d = q/gcd(k,q).
The equality is expressed with multiplication by the positive
denominator, using the native Möbius counters up to q inclusive. -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)

private def agreementSyntax (i q k : PTm n) : BFm n :=
  let d := step k q
  let b := sizeAt i q
  .eq (qmul (signed (sizeAt i d) zero) (traceAt i q k))
    (signed (b*muP i d) (b*muN i d))

theorem agreement_all (i k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] agreement i q k := by
  ipra_binduct i (agreementSyntax (var 0) (Syn.shift q) (Syn.shift k)) using [subst_agreement]
  · unfold agreement traceAt sizeAt
    dsimp only
    ipra_rw [rank_zero eB q,rank_zero eB (step k q)] using [subst_ramanujan,subst_degree,subst_ratio]
    exact ratio_initial q k _
  · ipra_step [ih] with [hq] using [subst_agreement]
    exact agreement_next hq ih

theorem trace_formula (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let d := step k q
    Γ ⊢[PRAAx] qmul (signed (phi d) zero) (traceProduct q k zero) ≐
      signed (phi q * muP (succ q) d) (phi q * muN (succ q) d) := by
  intro d
  have hd := order_positive k hq
  have u := dvd_le' (Common.pos_of_one_le hd) (order_divides k hq) (Common.pos_of_one_le hq)
  have t := agreement_all (succ q) k hq
  unfold agreement at t
  dsimp only at t
  ipra_rw [size_final hd u,size_final hq (le_refl _)] at t using [subst_ratio]
  exact t

#print axioms trace_formula

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
