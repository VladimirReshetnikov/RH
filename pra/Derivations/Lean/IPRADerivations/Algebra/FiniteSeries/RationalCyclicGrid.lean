import IPRADerivations.Algebra.FiniteSeries.CyclicGridLift
import IPRADerivations.Algebra.FiniteSeries.CyclicGridDifferences
import IPRADerivations.Algebra.FiniteSeries.RationalCyclicDifferences
import IPRADerivations.Algebra.FiniteSeries.CoordinateTraceTable

/-! # A rational word table for any Fourier grid of fixed period

The root, extension and prime-power precision enter only the comparison.
The table uses the cyclic multiplication tensor and signed shifts. -/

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
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le subst_num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cyclicWordBody (M : ℕ) : PTm 2 :=
  select (eqb (inst2 wordMask (var 0) (fstT (var 1))) zero) scalarZero
    (rationalCyclicRead M (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0)))

def rationalCyclicGrid (M : ℕ) (m d L t K a w Y : PTm n) :=
  let B := coordinateFourierGrid m d L t K a w Y
  sequence (cyclicWordBody M) (wordLength d L) (pairT (pairT d L) (pairT m B))
ipra_subst rationalCyclicGrid [subst_sequence,subst_wordLength,subst_coordinateFourierGrid]

theorem rational_cyclic_grid_at (M : ℕ) (m d L t K a w Y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let B := coordinateFourierGrid m d L t K a w Y
    Γ ⊢[PRAAx] entry (rationalCyclicGrid M m d L t K a w Y) i ≐
      select (eqb (inst2 wordMask i (pairT d L)) zero) scalarZero (rationalCyclicRead M m (entry B i)) := by
  intro B
  refine (sequence_decode (cyclicWordBody M) hi).eqTrans ?_
  ipra_rw [word_mask_at] using [subst_inst2,subst_select,subst_eqb]
  ipra_eval [cyclicWordBody,subst_select,subst_eqb,subst_inst2,subst_scalarZero,subst_rationalCyclicRead,subst_entry]

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [PackedMonicCoefficients] [UnitReduction]

theorem rational_cyclic_grid_entry (p k F R S Z X d L t m K a w Y u i : PTm n) {M : ℕ}
    (size : 2 ≤ M) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] m ≐ num M) (fit : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers (pw p k) F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) (pw p k) ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let r := weightedRoot q one one
    let U := coeffUnit q m r zero
    let V := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let B := matrixProduct q F R S d L (w*m) V (scaledRationalSeries p k F R S X d Y)
    (Γ ⊢[PRAAx] scaledPrefix p k m r zero U (succ d) Y (scaledRationalSeries p k m r zero U d Y)) →
    (Γ ⊢[PRAAx] scaledWordAt p k F R S X d L i
      (entry (rationalCyclicGrid M m d L t K a w Y) i) (entry B i)) := by
  intro q r U V B hy
  have dim := le_congr (.eqRefl _) hm.eqSymm (num_le size)
  have vec := cleared_words_at (cyclic_grid_lift p k m d L t K a w Y hp hq dim fit hy) hi
  let y := pairT (pairT p k) Y
  have grid := cyclic_grid_differences scaledRationalBody q F R S Z d L t m K a w y u i
    size hq hF hR hm fit hz inv hi
  have scalar := matrix_rescale_scalar scaledRationalBody q F R S X d L (w*m) V y i _ hq hF hR hi grid
  exact scaled_masked_word hp hi (matrix_product_support _ _ _ _ _ _ _ _ _)
    (scaled_entry_cyclic_read _ _ _ _ _ _ _ _ _ _ _ hp hq dim hm vec scalar)
    (rational_cyclic_grid_at M _ _ _ _ _ _ _ _ _ hi)

theorem rational_cyclic_grid (p k F R S Z X d L t m K a w Y u : PTm n) {M : ℕ}
    (size : 2 ≤ M) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] m ≐ num M) (fit : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers (pw p k) F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) (pw p k) ≐ one) :
    let q := pw p k
    let r := weightedRoot q one one
    let U := coeffUnit q m r zero
    let V := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let B := matrixProduct q F R S d L (w*m) V (scaledRationalSeries p k F R S X d Y)
    (Γ ⊢[PRAAx] scaledPrefix p k m r zero U (succ d) Y (scaledRationalSeries p k m r zero U d Y)) →
    (Γ ⊢[PRAAx] scaledWords p k F R S X d L (rationalCyclicGrid M m d L t K a w Y) B) := by
  dsimp only [scaledWords]
  intro hy
  ipra_enter [hi] with [hp,hq,hF,hR,hm,fit,hz,inv,hy] using
    [subst_wordLength,subst_entry,subst_scaledWordAt,subst_rationalCyclicGrid,subst_matrixProduct,
     subst_scaledRationalSeries,subst_copyMatrix,subst_fourierTable,subst_scaledPrefix,subst_coeffUnit,
     subst_weightedRoot,subst_separatedPowers,subst_prime,subst_num,pw,rem]
  exact rational_cyclic_grid_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ size hp hq hF hR hm fit hz inv hi hy

#print axioms rational_cyclic_grid_at
#print axioms rational_cyclic_grid_entry
#print axioms rational_cyclic_grid

end LeanProofs.IPRA.Algebra.FiniteSeries
