import IPRADerivations.Algebra.FiniteSeries.CorrectedMatrixProduct
import IPRADerivations.Algebra.FiniteSeries.CyclicEvaluation
import IPRADerivations.Algebra.FiniteSeries.SourceMap

/-! # Compute a weighted cyclic product using a trace independent of the Fourier root -/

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

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def correctionPrefactor (f : PTm 2) (p F R S X d L C H W Y M x : PTm n) :=
  let k := d+d
  let q := pw p k
  let y := tripleData q F R S d L M (pairT p (correctedSeries f p k F R S X d Y x))
  totalPrefactor matrixQuotientBody q F R S d L C H W y
omit [Coefficients] in
ipra_subst correctionPrefactor [subst_totalPrefactor,subst_tripleData,subst_correctedSeries,pw]

def matrixResidual (q F R S p d L C H W Y M : PTm n) :=
  let V := tripleData q F R S d L Y (formData q F R S d L M)
  residualProduct (evalFormBody matrixRowBody) q F R S p d L C H W V
omit [Coefficients] in
ipra_subst matrixResidual [subst_residualProduct,subst_tripleData,subst_formData]

theorem corrected_cyclic_top [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (f : PTm 2) (p F R S X Z d L t m K a w l C Y x e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers (pw p (d+d)) F R S Z m)
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p (d+d)) F x)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) (correctedSeries f p (d+d) F R S X d Y x))
    (word : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p (d+d)
    let i := wordIndex d L e d
    let M := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let W := copyWeights m w (constantWeights m l)
    let A := tracedSum f q F R S d L t m K a w l x
    let U := correctionPrefactor f p F R S X d L C (w*m) W Y M x
    Γ ⊢[PRAAx] entry (extendedSource p d L F R S X (wordTable d L q F U) A) i ≐
      entry (matrixResidual q F R S p d L C (w*m) W Y M) i := by
  intro q i M W A U
  have tr := cyclic_evaluation f q F R S Z d L t m K a w l x hq hF hR hm hL hz
  have eq := source_congr p d F R S X (wordLength d L) (wordTable d L q F U) A _ tr.eqSymm
  refine (entry_congr eq (.eqRefl i)).eqTrans ?_
  exact corrected_matrix_top f p (d+d) F R S X d L C (w*m) W Y M x e hp (le_add_right d d)
    hq hF hR low div word

#print axioms corrected_cyclic_top

end LeanProofs.IPRA.Algebra.FiniteSeries
