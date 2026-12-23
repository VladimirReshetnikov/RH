import IPRADerivations.Algebra.DividedPowers.TranslatedMatrixPower
import IPRADerivations.Algebra.FiniteSeries.MatrixResidualRescale
import IPRADerivations.Algebra.FiniteSeries.RationalUnscaledTarget
import IPRADerivations.Algebra.FiniteSeries.ScaledBlockAgreement

/-! # Recover a translated product from a rescaled rational jet

Apply the common change of variable once to the entire product. Pull
the prefactor back by the inverse unit. At a supported top degree the
remaining factor is a power of the indicated natural scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {Γ : List (Fm PTm 1)}

/-- The rational grid B is for the rescaled jet T. The matrix M and
the row multiplicity r are unchanged throughout the comparison. -/
theorem translated_matrix_rescaled_read (p k F R S X d L a h m w M A B r e j z u T : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d L))
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d L B
      (matrixProduct (pw p k) F R S d L (w*m) M T))
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] word d L e j) (hj : Γ ⊢[PRAAx] le j d)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p k) F R S u z ≐ coeffUnit (pw p k) F R S)
    (eq : Γ ⊢[PRAAx] jetRescale (pw p k) F R S (succ d) z (curveSeries p k F R S X d a h) ≐ T) :
    let q := pw p k
    let C := integralWordTable p k F R S X d L A
    let C' := wordPreimage q F R S d L u (wordTable d L q F C)
    let W := copyWeights m w (constantWeights m r)
    let Y := curveProgram (matrixProgram q F R S d L M) p k F R S X d L a h (var 0)
    let P := residualProduct Y q F R S p d L C' (w*m) W (var 0)
    Γ ⊢[PRAAx] scaledEntry p k F R S X j (wordPowerRead d L (rationalWordTable d L A) B r e j)
      (entry (wordRescale q F R S d L z P) (wordIndex d L e j)) := by
  intro q C C' W Y P
  let Y₀ := curveSeries p k F R S X d a h
  let x := formData q F R S d L M
  have prod := translated_matrix_power p k F R S X d L a h m w M C' r hp hq hF hR
  have change := rescale_dilated_forms matrixRowBody q F R S d L z (w*m) x Y₀ T r p C'
    hq hF hR (matrix_body_forms _ _ _ _ _ _ _ _) eq
  have pull := word_preimage_dilated_power q F R S d L z u (wordTable d L q F C) p
    (matrixProduct q F R S d L (w*m) M T) r hq hF hR inv (word_table_support _ _ _ _ _)
  have image := (word_rescale_congr q F R S d L (.eqRefl z) prod).eqTrans (change.eqTrans pull)
  exact scaled_entry_congr (.eqRefl _) (entry_congr image (.eqRefl _))
    (integral_word_power_read p k F R S X d L A B _ r e j hp hq hF hR ha hb hr hw hj)

/-- In degree g*j divide the rational read by b^j, where z^g = b.
In other degrees a vanishing rational read also suffices. -/
theorem translated_matrix_rescaled_block [UnitReduction]
    (p F R S X D U d L a h m w M A B r e z u T g b j y : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d L))
    (hb : Γ ⊢[PRAAx] scaledWords p (d+d) F R S X d L B
      (matrixProduct (pw p (d+d)) F R S d L (w*m) M T))
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] word d L e d)
    (pos : Γ ⊢[PRAAx] le one b) (away : Γ ⊢[PRAAx] neg (dvd p b)) :
    let k := d+d
    let q := pw p k
    let C := integralWordTable p k F R S X d L A
    let C' := wordPreimage q F R S d L u (wordTable d L q F C)
    let W := copyWeights m w (constantWeights m r)
    let Y := curveProgram (matrixProgram q F R S d L M) p k F R S X d L a h (var 0)
    let P := residualProduct Y q F R S p d L C' (w*m) W (var 0)
    let raw := wordPowerRead d L (rationalWordTable d L A) B r e d
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S u z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (curveSeries p k F R S X d a h) ≐ T) →
    (Γ ⊢[PRAAx] coeffPower q F R S z g ≐ coeffScale q F b (coeffUnit q F R S)) →
    (Γ ⊢[PRAAx] (d ≐ g*j ⋏ y ≐ unitWeight raw (pw b j)) ⋎ (raw ≐ scalarZero ⋏ y ≐ scalarZero)) →
    (Γ ⊢[PRAAx] blockAgreement p d F R S D X U y (entry P (wordIndex d L e d))) := by
  intro k q C C' W Y P raw root inv eq power value
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have read := translated_matrix_rescaled_read p k F R S X d L a h m w M A B r e d z u T
    hp hq hF hR ha hb hr hw (le_refl d) inv eq
  refine block_agreement_of_scaled_entry hp hd hD hF hR root ?_
  exact scaled_product_unscale p k F R S X d L z u g b
    (wordDilation q F d L p (wordTable d L q F C'))
    (weightedProduct Y q F R S (wordLength d L) (w*m) W (var 0))
    e j raw y hp hk hF hR pos away hw inv power read value

#print axioms translated_matrix_rescaled_read
#print axioms translated_matrix_rescaled_block

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
