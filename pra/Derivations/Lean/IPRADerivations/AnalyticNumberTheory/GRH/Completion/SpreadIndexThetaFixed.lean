import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBands
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFixed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedInput

/-! # Local bounds for the fixed algebraic data

Read the filling and packet weights at the same input as the fixed
determinant. Its two column intervals can have different bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralColumns (weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeCyclic (subst_normalized)
open TerminalThetaRows (weighted_band subst_polynomials subst_width)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p w u v g : PTm n}
variable (a : Data 1) (cut r : PTm 1)

theorem prefix_fixed {l : PTm n} (P : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hf : Γ ⊢[PRAAx] integralRect p
      (scaleMat w (scalarAt a.filling x) (scalarAt a.rows x) (scalarAt a.coordinates x))
      (scalarAt a.rows x) (scalarAt a.coordinates x))
    (hl : Γ ⊢[PRAAx] le l (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] primaryBand p u v g (scalarAt cut x) (scalarAt a.degree x)
      (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x) l) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] weightedTail p (multiply w (multiply (multiply u v) g))
      (scalarAt (fixedBlock a cut r P) x) b.rowCount zero l b.entryDegree := by
  simpa only [atInput,fixed,fixedBlock,scalarAt,subst_polynomials,subst_algebraic,subst_width,
    PTm.subst_mul,PTm.subst_pred] using weighted_band hp hh hf (selected_prefix hp hm hl hr src) (le_trans hl hr)

theorem selected_fixed (P : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hf : Γ ⊢[PRAAx] integralRect p
      (scaleMat w (scalarAt a.filling x) (scalarAt a.rows x) (scalarAt a.coordinates x))
      (scalarAt a.rows x) (scalarAt a.coordinates x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] primaryBand p u v g (scalarAt cut x) (scalarAt a.degree x)
      (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x) (scalarAt r x)) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] weightedTail p (multiply w (multiply (multiply u v) g))
      (scalarAt (fixedBlock a cut r P) x) b.rowCount zero (scalarAt r x) b.entryDegree :=
  prefix_fixed a cut r P x hp hm hh hf (le_refl _) hr src

theorem auxiliary_fixed (P : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hf : Γ ⊢[PRAAx] integralRect p
      (scaleMat w (scalarAt a.filling x) (scalarAt a.rows x) (scalarAt a.coordinates x))
      (scalarAt a.rows x) (scalarAt a.coordinates x))
    (src : Γ ⊢[PRAAx] auxiliaryBand p u g (scalarAt cut x) (scalarAt a.degree x)
      (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.columns x) (scalarAt a.group x) (scalarAt r x)) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] weightedTail p (multiply w (multiply (multiply u scalarOne) g))
      (scalarAt (fixedBlock a cut r P) x) b.rowCount (scalarAt r x) b.columnCount b.entryDegree := by
  simpa only [atInput,fixed,fixedBlock,scalarAt,subst_polynomials,subst_algebraic,subst_width,
    PTm.subst_mul,PTm.subst_pred] using
    weighted_band hp hh hf (auxiliary_packets (scalarAt a.support x) hp hm src) (le_refl _)

theorem fixed_gamma (x : PTm n)
    (src : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g
      (polynomial (scalarAt cut x) (scalarAt a.gamma x)) (scalarAt a.degree x)) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g b.gamma b.degree := by
  simpa only [atInput,fixed,scalarAt,subst_normalized,subst_polynomial] using
    RationalWeightedLocal.normalized_coefficients src

theorem fixed_volume (x : PTm n)
    (src : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g
      (polynomial (scalarAt cut x) (scalarAt a.volume x)) (scalarAt a.degree x)) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g b.volume b.degree := by
  simpa only [atInput,fixed,scalarAt,subst_normalized,subst_polynomial] using
    RationalWeightedLocal.normalized_coefficients src

#print axioms prefix_fixed
#print axioms selected_fixed
#print axioms auxiliary_fixed
#print axioms fixed_gamma
#print axioms fixed_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
