import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleRectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourEulerComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourIntegration

/-! # Signed assembly of the returned-root quadrature on the selected rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour

open Complex MeasureTheory Set
open OneSidedRectangleIntegral (boundary)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open RetainedHorizontalContourEulerComparison (horizontalIntegral horizontalPoles)
open scoped Interval BigOperators

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two eval_zero)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedRightContourRootSum (quotientFold)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh crossingCount)
open RetainedRectangleResidueSampling (residueFold selected_residue_fold_error)
open RetainedRightContourContinuousMargin (split_continuous_margin split_buffer_factors)
open RetainedRightContourFoldReading (retainedPoleSum)
open RetainedRightContourPoleQuadrature (poleSum)
open RetainedRightContourIntegration (rightIntegral quotientSample errorNumerators)
open RetainedHorizontalContourPoleQuadrature (kernelCap kernelSlope horizontal_quotient_error)
open ComplexQuarticTableReading (imaginaryArgument)
open OneSidedPerronInversion (eulerPoint eulerPoint_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The checked quotient fold on one of the selected horizontal sides. -/
abbrev horizontalSample (p y h q ordinal J k S L a b : PTm n) : PTm n :=
  quotientFold (buffer q ordinal J k) (queryRows J S L a b) (weightRows p y h S L a b) (rowCount S L)

/-- The horizontal error for mesh denominators and the actual returned root count. -/
noncomputable def horizontalBudget (p y h S L A B R : PTm n) (e : Fin n → ℕ) (t : ℝ) : ℝ :=
  let s := termValue S e
  let N := termValue (rowCount S L) e
  let Y := termValue y e+termValue h e
  let η := (termValue A e : ℝ)/termValue B e
  let D := (termValue (length R) e : ℝ)
  let P := D/η
  let C := kernelSlope (termValue y e) (termValue h e) t*P+
    kernelCap (termValue y e) (termValue h e) t*(D/η^2)
  (N : ℝ)*(C/(s : ℝ)^2+
    2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e)))

private theorem horizontal_sample_error (p y h q ordinal J k S L a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (ht : termValue a e ≠ termValue b e)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := (termValue L e : ℝ)/termValue S e
    let t := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
    ‖horizontalIntegral (termValue y e) (termValue h e) c t (horizontalPoles ids α t)-
      readGaussian (horizontalSample p y h q ordinal J k S L a b) e‖ ≤
      horizontalBudget p y h S L A B R e t :=
  horizontal_quotient_error p y h q ordinal J k S L a b A B e valid hS hL hA hB hs hy hh ht hex

/-- Combine the actual bottom, top, right, and crossed-kernel folds at
one selected report rectangle. The upward left integral is retained as
an analytic term. Its boundary clearance and both horizontal height
clearances are the input certificates for the selected lines. -/
theorem selected_signed_fold_error (p y h q ordinal J k H N M a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) (hJ : 0 < termValue J e)
    (ha : termValue a e ≤ termValue N e) (hb : termValue b e ≤ termValue M e)
    (hWin : termValue J e+1 ≤ termValue H e)
    (hLeft : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
      ∀ i < termValue (length R) e, (physicalRoot (entry R (num i)) J e).re ≠ c)
    (hHorizontal : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
      let η := (termValue A e : ℝ)/termValue B e
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im| ∧
        η ≤ |-t-(readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let Y := termValue y e+termValue h e
    let C := errorNumerators y h q ordinal J k H e
    let rerr := (termValue (crossingCount J S L U R) e : ℝ)*
      (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e)))
    let sampleBottom := readGaussian (horizontalSample p y h q ordinal J k S L zero U) e
    let sampleTop := readGaussian (horizontalSample p y h q ordinal J k S L U zero) e
    let sampleRight := readGaussian (quotientSample p y h q ordinal J k S H U) e
    let sampleResidue := readGaussian (residueFold p y h J S L U R) e
    ‖sampleBottom-sampleTop+sampleRight-leftIntegral (termValue y e) (termValue h e) ids α c t-
      ((2 : ℂ)*Real.pi*I)*sampleResidue‖ ≤
      horizontalBudget p y h S L A B R e (-t)+horizontalBudget p y h S L A B R e t+
      (2*t)*(C.1/(termValue S e : ℝ)+C.2/(2 : ℝ)^(termValue p e))+2*Real.pi*rerr := by
  intro T R ids α c t S L U
  let η := (termValue A e : ℝ)/termValue B e
  let Y := termValue y e+termValue h e
  let K := smoothingKernel (termValue y e) Y (termValue h e)
  obtain ⟨hS,left,height⟩ := read_selected_mesh J N M a b e hN hM
  have hc := OneSidedLeftMesh.abscissa_mem hN ha
  have hc₂ : c ≤ 2 := hc.2.trans (by norm_num)
  have ht := OneSidedHorizontalMesh.height_mem (termValue J e : ℝ) hM hb
  have ht₀ : 0 < t := (Nat.cast_pos.2 hJ).trans_le ht.1
  have htH : t ≤ (termValue H e : ℝ) := ht.2.trans (by exact_mod_cast hWin)
  have hSr : (0 : ℝ) < termValue S e := Nat.cast_pos.2 hS
  have hU : 0 < termValue U e := by
    have hp : (0 : ℝ) < (termValue U e : ℝ)/termValue S e := height.symm ▸ ht₀
    exact_mod_cast (div_pos_iff.1 hp).resolve_right (fun h => (not_lt_of_ge hSr.le) h.2) |>.1
  have hL : termValue L e ≤ 2*termValue S e := by exact_mod_cast (div_le_iff₀ hSr).1 (left.trans_le hc₂)
  have hUW : termValue U e ≤ termValue S e*termValue H e := by
    have h := (div_le_iff₀ hSr).1 (height.trans_le htH); rw [_root_.mul_comm] at h; exact_mod_cast h
  let Δ := le one S :: le L (two*S) :: le U (S*H) :: Γ
  have hval : ∀ φ ∈ Δ, naturalTerms.Holds φ e := fun φ hm => by
    simp only [Δ, List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | mem
    · exact (holds_le _ _ e).2 hS
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul, eval_two] using hL)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul] using hUW)
    · exact valid _ mem
  have hη : 0 < η := div_pos (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hA e valid)))
    (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hB e valid)))
  have top : imaginaryArgument (termValue U e) (termValue (zero : PTm n) e) (termValue S e) = t := by
    simpa only [imaginaryArgument, eval_zero, Nat.cast_zero, _root_.sub_zero] using height
  have bottom : imaginaryArgument (termValue (zero : PTm n) e) (termValue U e) (termValue S e) = -t := by
    simpa only [imaginaryArgument, eval_zero, Nat.cast_zero, _root_.zero_sub, neg_div] using congrArg Neg.neg height
  have hm : termValue U e ≠ termValue (zero : PTm n) e := by rw [eval_zero]; exact hU.ne'
  have eTop := horizontal_sample_error p y h q ordinal J k S L U zero A B e hval
    (Prf.hyp0 : Δ ⊢[PRAAx] le one S) Prf.hyp0.wk hA.wk.wk.wk hB.wk.wk.wk hs.wk.wk.wk hy hh hm
    (fun i hi => by rw [top]; exact (hHorizontal i hi).1)
  have eBottom := horizontal_sample_error p y h q ordinal J k S L zero U A B e hval
    (Prf.hyp0 : Δ ⊢[PRAAx] le one S) Prf.hyp0.wk hA.wk.wk.wk hB.wk.wk.wk hs.wk.wk.wk hy hh hm.symm
    (fun i hi => by rw [bottom]; exact (hHorizontal i hi).2)
  have eRight := RetainedRightContourIntegration.quotient_error p y h q ordinal J k S H U e hval
    hq.wk.wk.wk ho.wk.wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] le one S) hH.wk.wk.wk hk.wk.wk.wk
    Prf.hyp0.wk.wk hs.wk.wk.wk hy hh
  have eResidue := selected_residue_fold_error p y h q ordinal J k N M a b e hy hh hN hM
  have hRight (v : ℝ) (hv : v ∈ Icc (-t) t) (i : ℕ) (hi : i ∈ ids) : eulerPoint v ≠ α i := by
    have lower := split_continuous_margin q ordinal J k H e valid hq ho hH hk hs v
      ⟨(neg_le_neg htH).trans hv.1, hv.2.trans htH⟩
    rw [split_buffer_factors q ordinal J k e valid hs] at lower
    have hn := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/8).trans_le lower)
    exact fun he => (OneSidedSplitPolynomial.eval_splitPolynomial_ne_zero_iff.mp hn).2 i hi
      (sub_eq_iff_eq_add.mpr he)
  have no_boundary (i : ℕ) (hi : i ∈ ids) : α i ∉ boundary c 2 (-t) t := fun hz => by
    have live : i < termValue (length R) e := Finset.mem_range.1 hi
    have him : (α i).im = (readGaussian (entry R (num i)) e).im := by
      simp only [α, physicalRoot, Complex.add_im, Complex.natCast_im, _root_.add_zero]
    simp only [boundary, mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with ⟨_, hb | ht⟩ | ⟨hl | hr, hv⟩
    · have := (hHorizontal i live).2; rw [← him, hb, sub_self, abs_zero] at this; exact not_le_of_gt hη this
    · have := (hHorizontal i live).1; rw [← him, ht, sub_self, abs_zero] at this; exact not_le_of_gt hη this
    · exact hLeft i live hl
    · exact hRight (α i).im hv i hi ((eulerPoint_eq (α i).im).trans (Complex.ext hr.symm rfl))
  have exact_signed :
      horizontalIntegral (termValue y e) (termValue h e) c (-t) (horizontalPoles ids α (-t))-
      horizontalIntegral (termValue y e) (termValue h e) c t (horizontalPoles ids α t)+
      rightIntegral y h q ordinal J k e t-leftIntegral (termValue y e) (termValue h e) ids α c t =
      ((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α c 2 (-t) t, K (α i)) := by
    simpa only [rightIntegral, leftIntegral, verticalPoleIntegral, retainedPoleSum, poleSum,
      eulerPoint_eq, α, physicalRoot, T, R, ids, K] using
      weighted_roots_rectangle ids α c t (termValue y e) (termValue h e)
        ((by norm_num : (0 : ℝ) < 1/4).trans_le hc.1) hc₂ ht₀.le hy hh no_boundary
  dsimp only at eBottom eTop eRight eResidue
  rw [left, bottom] at eBottom; rw [left, top] at eTop; rw [height] at eRight
  refine norm_signed_error exact_signed eBottom eTop eRight eResidue ?_
  rw [norm_mul, norm_mul, Complex.norm_I, _root_.mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour
