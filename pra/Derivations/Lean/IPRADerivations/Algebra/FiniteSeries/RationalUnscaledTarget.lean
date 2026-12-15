import IPRADerivations.Algebra.FiniteSeries.RationalRootUnscale
import IPRADerivations.Algebra.FiniteSeries.RationalDegreeFactor
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # Recover the top coefficient of a product after rescaling

The change of variable has an invertible scale z with z^a = b.
The independent parameter X satisfies X^D = pU. Neither degree
is tied to the width of the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)

variable [Coefficients] [ModularCoefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_product_unscale (p k F R S X d L z w a b A B e j x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] le one b) (coprime : Γ ⊢[PRAAx] neg (dvd p b))
    (he : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p k
    let P := jetMul q F R S (wordLength d L) A B
    let i := wordIndex d L e d
    (Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S)) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X d x (entry (wordRescale q F R S d L z P) i)) →
    (Γ ⊢[PRAAx] (d ≐ a*j ⋏ y ≐ unitWeight x (pw b j)) ⋎ (x ≐ scalarZero ⋏ y ≐ scalarZero)) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X d y (entry P i)) := by
  intro q P i inv power read cases
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine scaled_entry_unscale p k F R S X d L z w a b P e d j x y hp hk hF hR hb coprime he
    (le_refl d) ?_ inv power read cases
  exact (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (jet_product_unit_right _ _ _ _ _ _ _ hq hF hR)

theorem unscaled_product_target (p F R S D X U V d L z w a b A B e j x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hD : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one b)
    (coprime : Γ ⊢[PRAAx] neg (dvd p b)) (he : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p (d+d)
    let P := jetMul q F R S (wordLength d L) A B
    let i := wordIndex d L e d
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S)) →
    (Γ ⊢[PRAAx] scaledEntry p (d+d) F R S X d x (entry (wordRescale q F R S d L z P) i)) →
    (Γ ⊢[PRAAx] (d ≐ a*j ⋏ y ≐ unitWeight x (pw b j)) ⋎ (x ≐ scalarZero ⋏ y ≐ scalarZero)) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      coeffMul q F R S (degreeFactor q F R S X V D d) (entry P i) ≐ clearedScalar p d F R S y) := by
  intro q P i root unit inv power read cases
  have hk := le_trans hd (le_add_right d d)
  have entry := scaled_product_unscale p (d+d) F R S X d L z w a b A B e j x y hp hk hF hR hb
    coprime he inv power read cases
  exact scaled_entry_target _ _ _ _ _ _ _ _ _ _ _ hp (le_trans hp.andE₁ (le_base_pw hk))
    hF hR hD entry root unit

#print axioms scaled_product_unscale
#print axioms unscaled_product_target

end LeanProofs.IPRA.Algebra.FiniteSeries
