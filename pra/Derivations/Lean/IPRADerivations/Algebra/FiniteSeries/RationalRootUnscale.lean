import IPRADerivations.Algebra.FiniteSeries.RationalRescale
import IPRADerivations.Algebra.FiniteSeries.RationalRootDivision
import IPRADerivations.Algebra.FiniteSeries.RescaleScalarDegree
import IPRADerivations.Algebra.FiniteSeries.PrimePowerUnscale

/-! # Undo a change of variable at a selected word

When z^a is the natural scalar b, degree a*j costs division by b^j.
A vanishing rational read descends in every degree using the inverse
of z. Only the rescaled entry at the selected word is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_power)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_unscale (p k F R S X d L z w a b P e t j x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] le one b) (coprime : Γ ⊢[PRAAx] neg (dvd p b))
    (he : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let q := pw p k
    let N := wordLength d L
    let i := wordIndex d L e t
    (Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) P ≐ P) →
    (Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S)) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X t x (entry (wordRescale q F R S d L z P) i)) →
    (Γ ⊢[PRAAx] (t ≐ a*j ⋏ y ≐ unitWeight x (pw b j)) ⋎ (x ≐ scalarZero ⋏ y ≐ scalarZero)) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X t y (entry P i)) := by
  intro q N i fixed inv power read cases
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  ipra_cases cases as [hit,miss] with [hp,hk,hq,hF,hR,fixed,power,he,ht,coprime,hb,inv,read]
  · have change := (rescale_unit_fixed_degree q F R S d L z a b P e t j
      hq hF hR fixed power he ht hit.andE₁).eqSymm
    have eq := unscale_prime_power_entry p k F R S N b j P i _ hp hk coprime
      fixed (word_index_lt _ _ _ _ he ht) change
    exact scaled_entry_congr hit.andE₂ eq (scaled_entry_divide _ hp hk
      (pw_one_le hb j) (prime_not_dvd_power _ _ _ hp coprime) read)
  · have raw := scaled_entry_preimage p k F R S X d L z w P _ e t x hq hF hR he ht inv fixed (.eqRefl _) read
    refine scaled_entry_congr miss.andE₂ (.eqRefl _) ?_
    exact scaled_entry_zero_root p k F R S _ X t _ hp
      (scaled_entry_congr miss.andE₁.eqSymm (.eqRefl _) raw)

#print axioms scaled_entry_unscale

end LeanProofs.IPRA.Algebra.FiniteSeries
