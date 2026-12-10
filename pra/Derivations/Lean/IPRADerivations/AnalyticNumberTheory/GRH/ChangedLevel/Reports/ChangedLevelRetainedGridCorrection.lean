import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservationTable
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionUnitSamples

/-!
# The prime chain reads the actual retained grid correction

At a prime dividing the source modulus the original character
observation is exactly zero. The unit cap preserves that zero.
Thus the shared grid table meets the exact product-reindexing premise.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRetainedGridCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' gcd_greatest' eq_of_dvd' pos_of_eq_mul)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelPrimeMask (mask)
open ChangedLevelPrimeProduct (chainProduct chain_product_eq_correction)
open GaussianEulerCorrection (correction)
open GaussianEulerCorrectionUnitSamples (unitSamples unitCorrection unit_samples_at)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (checker_boolean)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GeneratedExponentTables (count)
open LocalEulerObservationTable (retainedTable retainedTable_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem source_mask_nonunit (p q : PTm n) (h : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] neg (gcd p q ≐ one) := by
  have pct : Γ ⊢[PRAAx] isP p*eqb (rem q p) zero ≐ one := by simpa only [mask,inst2_e] using h
  have hp : Γ ⊢[PRAAx] isP p ≐ one :=
    .orE (isP_01 p) (succ_ne_zero' _ (pct.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))) Prf.hyp0
  have prime := prime_of_isP hp
  have pp := Common.pos_of_two_le prime.andE₁
  have g := gcd_greatest' pp (dvd_self' pp)
    (Common.eq_of_eqb (((congrMul hp (.eqRefl (eqb (rem q p) zero))).eqTrans (one_mul _)).eqSymm.eqTrans pct))
  exact .impI (.impE (not_dvd_one prime.andE₁.wk) (dvd_congr Prf.hyp0 g.wk))

theorem retained_entry_zero (q a s Q S H i j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] lt p (succ Q)) (hon : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] entry (retainedTable q a s Q S H i j) p ≐ qzero :=
  (retainedTable_entry q a s Q S H i j p hp).eqTrans
    ((qmul_congr (ChangedLevelPrimePrefix.source_sample_zero q a (s+two) p hq ha (source_mask_nonunit p q hon))
      (.eqRefl (LocalEulerObservation.exponential p s S H i j))).eqTrans (qmul_zero_left _))

theorem unit_retained_entry_zero (q a s Q S H i j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] lt p (succ Q)) (hon : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] entry (unitSamples Q (retainedTable q a s Q S H i j)) p ≐ qzero :=
  (unit_samples_at Q _ p hp).eqTrans (.orE (checker_boolean _ one one) (sel_zero Prf.hyp0)
    ((sel_one Prf.hyp0).eqTrans (retained_entry_zero q a s Q S H i j p hq ha hp hon).wk))

/-- The computed correction at the retained packet and actual grid
vertex is the product of the first-introduction edge factors on the
same unit-capped observation table. -/
theorem retained_unit_correction_as_chain (q Q a s S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let T := retainedTable q a s Q S H i j
    Γ ⊢[PRAAx] chainProduct q (quo Q q) (unitSamples Q T) ≐ unitCorrection Q T := by
  let Z := unitSamples Q (retainedTable q a s Q S H i j)
  have e := eq_of_dvd' hq hdiv
  refine (chain_product_eq_correction q (quo Q q) Z (Common.one_le_of_pos hq)
    (Common.one_le_of_pos (pos_of_eq_mul hQ e)) ?_).eqTrans ?_
  · ipra_enter [hp, hmask] with [hq, ha, he := congrSucc e.eqSymm]
      using [Z, GeneratedExponentTables.subst_count, GaussianEulerCorrectionUnitSamples.subst_unitSamples,
        LocalEulerObservationTable.subst_retainedTable]
    exact unit_retained_entry_zero _ _ _ _ _ _ _ _ (var 0) hq ha (lt_congr (.eqRefl _) he hp) hmask
  · have target : Γ ⊢[PRAAx] correction (q*quo Q q) Z ≐ correction Q Z := by
      ipra_congr (correction (var 0) (var 1) : PTm 2) with [e.eqSymm, .eqRefl Z]
    exact target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRetainedGridCorrection
