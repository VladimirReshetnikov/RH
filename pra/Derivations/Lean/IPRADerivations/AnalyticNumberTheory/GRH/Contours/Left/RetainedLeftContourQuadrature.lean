import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleSums
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedContour

/-! # Error for the exact upward left-edge quotient fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourQuadrature

open Set MeasureTheory
open OneSidedHorizontalError (smoothingKernel)
open RetainedLeftContourKernel (kernelCap kernelSlope kernel_cap kernel_change rowWeight row_weight_error)
open RetainedLeftContourFold (leftPoleSum quotientSample read_left_quotient mesh_point_eq)
open RetainedRightContourQuadrature (windowNode equal_mesh_error)
open LeanProofs.IPRA.Analysis.NormedRingEstimates (norm_mul_sub_mul_le_of_change)
open RetainedSelectedSignedContour (leftIntegral)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh)
open scoped BigOperators Interval

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Mesh and phase allowance for the original upward left sampler. -/
noncomputable def errorBudget (p y h S U R : PTm n) (e : Fin n → ℕ) (η : ℝ) : ℝ :=
  let s := termValue S e
  let u := termValue U e
  let y₀ := termValue y e
  let h₀ := termValue h e
  let d := termValue (length R) e
  let Y := y₀+h₀
  let B := (d : ℝ)/η
  let C := kernelSlope y₀ h₀*B+kernelCap y₀ h₀*((d : ℝ)/η^2)
  (2*(u : ℝ))*(C/(s : ℝ)^2+
    (8*((Y : ℝ)^3+(y₀ : ℝ)^3)/((h₀ : ℝ)*s*(2 : ℝ)^(termValue p e)))*B)

/-- Error of the literal left quotient readback relative to the same
upward integral that occurs in the signed rectangle relation. -/
theorem left_quotient_error (p y h q ordinal J k S L U H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hc : (termValue L e : ℝ)/termValue S e ∈ Icc (1/4 : ℝ) 1)
    (η : ℝ) (hη : 0 < η)
    (hclear : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e,
        η ≤ |(physicalRoot (entry R (num i)) J e).re-(termValue L e : ℝ)/termValue S e|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := (termValue L e : ℝ)/termValue S e
    let height := (termValue U e : ℝ)/termValue S e
    ‖leftIntegral (termValue y e) (termValue h e) ids α c height-
      readGaussian (quotientSample p y h q ordinal J k S L U) e‖ ≤ errorBudget p y h S U R e η := by
  intro T R
  let s := termValue S e; let u := termValue U e; let c := (termValue L e : ℝ)/s; let height := (u : ℝ)/s
  let ids := Finset.range (termValue (length R) e); let α := fun i => physicalRoot (entry R (num i)) J e
  let y₀ := termValue y e; let h₀ := termValue h e; let Y := y₀+h₀
  let g := leftPoleSum R J e c; let K := fun t => smoothingKernel y₀ Y h₀ ⟨c,t⟩; let F := fun t => Complex.I*K t*g t
  let d := termValue (length R) e; let B := (d : ℝ)/η
  let C := kernelSlope y₀ h₀*B+kernelCap y₀ h₀*((d : ℝ)/η^2)
  let E := 8*((Y : ℝ)^3+(y₀ : ℝ)^3)/((h₀ : ℝ)*s*(2 : ℝ)^(termValue p e))
  let δ : ℝ := 1/s; let node := windowNode s u
  have hc₂ : c ≤ 2 := hc.2.trans (by norm_num)
  have hL : termValue L e ≤ 2*termValue S e := by
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.2 hS : (0 : ℝ) < s)).1 hc₂
  have no_pole (t : ℝ) (i : ℕ) (hi : i ∈ ids) : η ≤ ‖(⟨c,t⟩ : ℂ)-α i‖ := by
    refine (hclear i (Finset.mem_range.1 hi)).trans ?_
    rw [abs_sub_comm]
    exact Complex.abs_re_le_norm ((⟨c,t⟩ : ℂ)-α i)
  have amp (t : ℝ) : ‖g t‖ ≤ B := by
    simpa only [g, leftPoleSum, OneSidedPoleSums.poleSum, ids, α, d, B, Finset.card_range] using
      OneSidedPoleSums.pole_sum_cap ids α η ⟨c,t⟩ hη (no_pole t)
  have slope (t v : ℝ) : ‖g t-g v‖ ≤ ((d : ℝ)/η^2)*|t-v| := by
    simpa only [g, leftPoleSum, OneSidedPoleSums.poleSum, ids, α, d, Finset.card_range,
      RetainedLeftContourKernel.line_sub_norm] using
      OneSidedPoleSums.pole_sum_change ids α η ⟨c,t⟩ ⟨c,v⟩ hη (no_pole t) (no_pole v)
  have hK : 0 ≤ kernelCap y₀ h₀ := by unfold kernelCap; positivity
  have hKS : 0 ≤ kernelSlope y₀ h₀ := by unfold kernelSlope; exact mul_nonneg (by norm_num) hK
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hKS (div_nonneg (Nat.cast_nonneg _) hη.le))
    (mul_nonneg hK (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have lip (t v : ℝ) : ‖F t-F v‖ ≤ C*|t-v| := by
    change ‖Complex.I*K t*g t-Complex.I*K v*g v‖ ≤ _
    rw [_root_.mul_assoc,_root_.mul_assoc,← mul_sub,norm_mul,Complex.norm_I,_root_.one_mul]
    exact norm_mul_sub_mul_le_of_change (kernel_change y₀ h₀ hy hh c t v hc) (slope t v)
      (amp t) (kernel_cap y₀ h₀ hy hh ⟨c,v⟩ (by linarith [hc.1]) hc₂)
  have cont : ContinuousOn F (Icc (-height) height) :=
    (lipschitzOnWith_iff_dist_le_mul (K := ⟨C,hC⟩).2 fun t _ v _ => by
      change dist (F t) (F v) ≤ C*dist t v
      simpa only [dist_eq_norm,Real.norm_eq_abs] using lip t v).continuousOn
  have last : -height+((2*u : ℕ) : ℝ)*δ = height := by simp only [height,δ,Nat.cast_mul,Nat.cast_ofNat]; ring
  have node_eq (j : ℕ) : -height+(j : ℝ)*δ = node j := by dsimp only [height,δ,node,windowNode]; ring
  have mesh := equal_mesh_error F (-height) δ C (2*u) (by positivity) (by rw [last]; exact cont)
    (fun t _ v _ => lip t v) hC
  rw [last] at mesh; simp_rw [node_eq] at mesh
  let ideal := ∑ j ∈ Finset.range (2*u), (δ : ℂ)*F (node j)
  let sampled := ∑ j ∈ Finset.range (2*u), readGaussian (rowWeight p y h S L U (num j)) e*g (node j)
  have sampleErr : ‖ideal-sampled‖ ≤ ((2*u : ℕ) : ℝ)*E*B := by
    dsimp only [ideal,sampled]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (E*B) fun j _ => ?_).trans_eq
      (by rw [Finset.card_range,nsmul_eq_mul]; ring))
    rw [show (δ : ℂ)*F (node j)-readGaussian (rowWeight p y h S L U (num j)) e*g (node j) =
        ((Complex.I/(s : ℂ))*K (node j)-readGaussian (rowWeight p y h S L U (num j)) e)*g (node j) by
      simp only [F,δ,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]; ring, norm_mul]
    exact mul_le_mul (by
      simpa only [eval_numeral,mesh_point_eq,E,K,node,s,u,c,Y,y₀,h₀] using
        row_weight_error p y h S L U (num j) e hy hh hS hL hc.1) (amp _) (norm_nonneg _) (by dsimp only [E]; positivity)
  have read := read_left_quotient p y h q ordinal J k S L U H e valid hq ho hH hk hs hS fun i hi he =>
    not_le_of_gt hη (by simpa only [he,sub_self,abs_zero] using hclear i hi)
  change readGaussian (quotientSample p y h q ordinal J k S L U) e = sampled at read
  dsimp only; rw [read]
  exact ((show ‖(∫ t in -height..height, F t)-sampled‖ ≤ ‖(∫ t in -height..height, F t)-ideal‖+‖ideal-sampled‖ by
    simpa only [dist_eq_norm] using dist_triangle (∫ t in -height..height, F t) ideal sampled).trans
    (add_le_add mesh sampleErr)).trans_eq (by
      simp only [errorBudget,s,u,d,Y,y₀,h₀,B,C,E,δ,Nat.cast_mul,Nat.cast_ofNat]; ring)

/-- At the original selected report indices, use the common mesh of the
other three edges and keep their exact split root occurrences. -/
theorem selected_left_quotient_error (p y h q ordinal J k H N M a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hN : 0 < termValue N e) (hM : 0 < termValue M e)
    (ha : termValue a e ≤ termValue N e) (η : ℝ) (hη : 0 < η)
    (hclear : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤
        |(physicalRoot (entry R (num i)) J e).re-OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    ‖leftIntegral (termValue y e) (termValue h e) ids α c t-
      readGaussian (quotientSample p y h q ordinal J k S L U) e‖ ≤ errorBudget p y h S U R e η := by
  obtain ⟨hS,left,height⟩ := read_selected_mesh J N M a b e hN hM
  simpa only [left,height] using left_quotient_error p y h q ordinal J k (meshDenominator N M) (leftNumerator N M a)
    (heightNumerator J N M b) H e valid hq ho hH hk hs hy hh hS
    (by rw [left]; have h := OneSidedLeftMesh.abscissa_mem hN ha; exact ⟨h.1,h.2.trans (by norm_num)⟩)
    η hη (by simpa only [left] using hclear)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourQuadrature
