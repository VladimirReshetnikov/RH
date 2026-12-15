import IPRADerivations.Algebra.FiniteSeries.RescalePreimage
import IPRADerivations.Algebra.FiniteSeries.RationalRootFold

/-! # Recovering rational entries under an invertible change of variable

If rescaling a series by z gives a coefficient read at X, the original
coefficient is the same rational read at w X, where w is inverse to z.
This works at any word degree. A zero read is independent of the root. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_preimage (p k F R S X d L z w P B e t y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (wordAt : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let q := pw p k
    let N := wordLength d L
    let i := wordIndex d L e t
    (Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) P ≐ P) →
    (Γ ⊢[PRAAx] wordRescale q F R S d L z P ≐ B) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X t y (entry B i)) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S (coeffMul q F R S w X) t y (entry P i)) := by
  intro q N i inv fixed change read
  have pos := le_trans Common.one_le_two hq
  have back : Γ ⊢[PRAAx] wordRescale q F R S d L w B ≐ P := by
    refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) change.eqSymm).eqTrans ?_
    refine (word_rescale_comp _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    have id := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans inv
    exact (word_rescale_congr _ _ _ _ _ _ id (.eqRefl _)).eqTrans
      ((word_rescale_normalize _ _ _ _ _ _ _ hq hF hR).eqTrans fixed)
  refine .andI read.andE₁ ((entry_congr back.eqSymm (.eqRefl i)).eqTrans ?_)
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ (word_index_lt d L e t wordAt ht)).eqTrans ?_
  have degree := (word_index_read d L e t wordAt ht).andE₁
  refine (mul_pair_congr _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) degree) read.andE₂).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm)

theorem scaled_entry_zero_root [ModularCoefficients] (p k F R S X Y i a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scaledEntry p k F R S X i scalarZero a) :
    Γ ⊢[PRAAx] scaledEntry p k F R S Y i scalarZero a :=
  .andI h.andE₁ (h.andE₂.eqTrans ((scaled_rational_zero p k F R S X i hp).andE₂.eqTrans
    (scaled_rational_zero p k F R S Y i hp).andE₂.eqSymm))

#print axioms scaled_entry_preimage
#print axioms scaled_entry_zero_root

end LeanProofs.IPRA.Algebra.FiniteSeries
