import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalContour

/-!
# The one-sided rectangle for the actual quartic split

The left and horizontal selections and the right certified comparison
use the very same computed polynomial. The three moving edges have
explicit root clearances. The right edge has the certified value and
log-derivative bounds, and crossed roots lie left of the cutoff.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContour

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorDiskError (report_disk_inputs report_weighted_left_line)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorRightContour (read_precision certified_log_derivative returned_root_real_lt)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius safetyRadius_pos abscissa_mem)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedHorizontalContour (report_horizontal_phi)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (eval_splitPolynomial)
open scoped Interval BigOperators

variable {n : ℕ}

/-- A left-side smoothing weight from the report, indexed by absolute height. -/
noncomputable def weight (H j : ℕ) : ℝ :=
  if j = 0 then 8 else if j < H then 2/(j : ℝ) else 4*(H : ℝ)/(j : ℝ)^2

/-- The unit bins indexed by absolute height and choice of side of the real axis. -/
def bins (J : ℕ) : Finset (ℕ × Bool) := (Finset.range (J+1)).product Finset.univ

noncomputable def bottom (b : ℕ × Bool) : ℝ :=
  if b.2 then b.1 else -(b.1 : ℝ)-1

private theorem bin_height (b : ℕ × Bool) : |bottom b+1/2| ≤ (b.1 : ℝ)+1/2 := by
  have h : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
  unfold bottom
  split <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

private theorem meshDivisions_pos (degree J Y : ℕ) : 0 < meshDivisions degree J Y := by
  unfold meshDivisions
  positivity

/-- The right cutoff is strictly before the Euler line when `L` is positive. -/
theorem cutoff_lt_two (L : ℕ) (hL : 0 < L) : ComplexQuarticBoxCover.left L < 2 := by
  have hL₁ : 1 ≤ L := hL
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL₁
  have hden : (16 : ℝ) ≤ 16*L := by linarith
  have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hden
  unfold ComplexQuarticBoxCover.left
  linarith

theorem inBox_two {L H : ℕ} (hL : 0 < L) {t : ℝ} (ht : |t| ≤ (H : ℝ)) :
    ComplexQuarticBoxCover.InBox L H ⟨2,t⟩ :=
  ⟨(cutoff_lt_two L hL).le,by norm_num,ht⟩

theorem eval_ne_zero_of_lower {P : Polynomial ℂ} {z : ℂ} {D : ℕ} (hD : 0 < D)
    (hm : 1/(4*(D : ℝ)) ≤ ‖P.eval z‖) : P.eval z ≠ 0 := by
  intro he
  rw [he,norm_zero] at hm
  have hpos : (0 : ℝ) < D := by exact_mod_cast hD
  exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hpos))) hm

theorem leading_ne_zero_of_eval_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead z : ℂ}
    (hz : (OneSidedSplitPolynomial.splitPolynomial s α lead).eval z ≠ 0) : lead ≠ 0 := by
  intro he
  apply hz
  rw [eval_splitPolynomial,he,MulZeroClass.zero_mul]

theorem splitPolynomial_left_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead : ℂ}
    (hlead : lead ≠ 0) {c : ℝ} (hleft : ∀ i ∈ s, safetyRadius s.card < |c-(α i).re|) (t : ℝ) :
    (OneSidedSplitPolynomial.splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0 := by
  rw [eval_splitPolynomial]
  refine mul_ne_zero hlead (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun he => ?_)
  have hre : c = (α i).re := congrArg Complex.re he
  have hp := (safetyRadius_pos s.card).trans (hleft i hi)
  rw [hre,_root_.sub_self,abs_zero] at hp
  exact (_root_.lt_irrefl (0 : ℝ)) hp

theorem splitPolynomial_horiz_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead : ℂ}
    (hlead : lead ≠ 0) {t : ℝ} (hsep : ∀ i ∈ s, safetyRadius s.card < |t-(α i).im|) (x : ℝ) :
    (OneSidedSplitPolynomial.splitPolynomial s α lead).eval ⟨x,t⟩ ≠ 0 := by
  rw [eval_splitPolynomial]
  refine mul_ne_zero hlead (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun he => ?_)
  have him : t = (α i).im := congrArg Complex.im he
  have hp := (safetyRadius_pos s.card).trans (hsep i hi)
  rw [him,_root_.sub_self,abs_zero] at hp
  exact (_root_.lt_irrefl (0 : ℝ)) hp

theorem im_ne_of_safetyRadius {ι : Type*} {s : Finset ι} {α : ι → ℂ} {T : ℝ}
    (hhs : ∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) :
    ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im := fun i hi =>
  ⟨sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).1)),
    sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).2))⟩

theorem root_re_lt_of_inBox_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead : ℂ}
    {L rightHeight : ℕ} {T : ℝ} (hheight : T ≤ (rightHeight : ℝ))
    (hmargin : ∀ z, ComplexQuarticBoxCover.InBox L rightHeight z →
      (OneSidedSplitPolynomial.splitPolynomial s α lead).eval z ≠ 0) :
    ∀ i ∈ s, (α i).re ≤ 2 → |(α i).im| ≤ T → (α i).re < ComplexQuarticBoxCover.left L := by
  intro i hi hr ht
  apply _root_.lt_of_not_ge
  intro hre
  apply hmargin (α i) ⟨hre,hr.trans (by norm_num),ht.trans hheight⟩
  rw [eval_splitPolynomial,Finset.prod_eq_zero hi (_root_.sub_self _),MulZeroClass.mul_zero]

/-- Select the complete original rectangle from one certified box and
one literal split, with the original weighted left and horizontal bounds. -/
theorem report_contour (m J L rightHeight D s : PTm n) (e : Fin n → ℕ) (H Y : ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let leadingValue := readGaussian (leading m J k) e
    let P := reportPolynomial m J k e
    let F := (character (termValue m e) hm).LFunction
    let q := 4*termValue m e+1
    let jMax := termValue J e
    let d := fun j : ℕ => Real.log (1600*(q : ℝ)*(j+8)^2)
    let N := meshDivisions ids.card jMax Y
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (jMax : ℝ) (jMax+1) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |c-(α i).re|) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
        safetyRadius ids.card < |-T-(α i).im|) ∧
      (∀ t : ℝ, P.eval ⟨c,t⟩ ≠ 0) ∧
      (∀ x : ℝ, P.eval ⟨x,T⟩ ≠ 0 ∧ P.eval ⟨x,-T⟩ ≠ 0) ∧
      (∀ t : ℝ, |t| ≤ T → 1/(4*(termValue D e : ℝ)) ≤ ‖P.eval ⟨2,t⟩‖ ∧
        ‖P.derivative.eval ⟨2,t⟩/P.eval ⟨2,t⟩-deriv F ⟨2,t⟩/F ⟨2,t⟩‖ ≤
          (1/2 : ℝ)^(termValue s e)) ∧
      (∀ i ∈ ids, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
        (α i).re < ComplexQuarticBoxCover.left (termValue L e)) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi ids α leadingValue 0 ⟨c,t⟩‖)) ≤
          2800*(∑ v ∈ bins jMax, weight H v.1*d v.1) ∧
      (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,T⟩‖)+
        (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,-T⟩‖) ≤ 7200*d jMax := by
  let k := precision m J D s
  let R := reportRoots m J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  let q := 4*termValue m e+1
  let jMax := termValue J e
  let N := meshDivisions ids.card jMax Y
  let M := horizontalDivisions ids.card
  have hk : 3 ≤ termValue k e := by
    rw [show termValue k e = _ from read_precision m J D s e,
      QuarticSplitLogDerivative.comparisonPrecision]
    omega
  obtain ⟨a,ha,hleft,hleft_cost⟩ := report_weighted_left_line m J k e hm hk Y (bins jMax)
    bottom (fun v => weight H v.1) Prod.fst (fun v => ⟨2,bottom v+1/2⟩)
    (fun v _ => weight_nonneg H v.1) (by simp) (by simp) (fun v _ => bin_height v)
    (fun v hv => by
      have hv' := Finset.mem_range.1 (Finset.mem_product.1 hv).1
      omega)
  obtain ⟨b,hb,hT,hhoriz,hhoriz_cost⟩ := report_horizontal_phi m J k e hm hk hJ
  let c := abscissa N a
  let T := height jMax M b
  have hN : 0 < N := meshDivisions_pos ids.card jMax Y
  have hcleft : c ∈ Icc (1/4) (3/8) := abscissa_mem hN ha
  have hlead : leadingValue ≠ 0 := leading_ne_zero_of_eval_ne_zero (s := ids) (α := α) (z := 2) fun he => by
    have hz := (report_disk_inputs m J k e hm hk 0 (Nat.zero_le _) (2 : ℂ) (by simp) (by norm_num)).2
    change (1/8 : ℝ) ≤ ‖(reportPolynomial m J k e).eval 2‖ at hz
    rw [reportPolynomial,he,norm_zero] at hz
    norm_num at hz
  have hheight : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  refine ⟨a,ha,b,hb,hcleft,hT,hleft,hhoriz,
    splitPolynomial_left_ne_zero hlead hleft,
    fun x => ⟨splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhoriz i hi).1) x,
      splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhoriz i hi).2) x⟩,
    fun t ht => certified_log_derivative m J L rightHeight D s e hm hL hD hhi hc (inBox_two hL (ht.trans hheight)),
    fun i hi _ hr ht => returned_root_real_lt m J L rightHeight D s e hm hL hD hhi hc i
      (Finset.mem_range.1 hi) (hr.trans (by norm_num)) (ht.trans hheight),
    hleft_cost,hhoriz_cost⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContour
