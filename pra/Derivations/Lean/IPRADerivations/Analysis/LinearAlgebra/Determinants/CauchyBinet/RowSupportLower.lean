import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowSupportMinimum
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowSpanMass
import IPRADerivations.Core.BinderTactics

/-!
# The first terminal row support cut

A nonzero null vector for the prefix gives a mask of the global rows that
vanish on that vector. All omitted rows extend the prefix. The literal
weighted extension mass is therefore at least the computed first support
minimum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportLower

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape nullRows subst_nullRows rowDot)
open LeanProofs.IPRA.Analysis.GaussianRationalFreeColumnVector (nonzeroVector)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (hasNonzeroNull)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanExtension (row_extension_bit_of_visible)
open TerminalRowSpanMass (extensionRowMass subst_extensionRowMass row_sum_le_extension_mass
  short_selection_has_nonzero_null rowMassLower extension_bounds_of_row_mass_lower)
open TerminalRowSupportMinimum (omega subst_omega omittedBody omitted_body_at kernelMask subst_kernelMask
  kernel_mask_at row_dot_vector omega_one_le_kernel_visible)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At any prefix, a nonzero null vector proves a lower bound on the extension mass. -/
theorem omega_one_le_extension_mass_of_null (w : PTm 2) (A b N x R v l : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N)
    (hNull : Γ ⊢[PRAAx] nullRows (rowSelectionTable A (digitRows b R v) R N) R N l)
    (hl : Γ ⊢[PRAAx] nonzeroVector l N) :
    Γ ⊢[PRAAx] le (omega w A b N one (validityData A b N x))
      (extensionRowMass w A b N x R v) := by
  refine le_trans (omega_one_le_kernel_visible w A b N (validityData A b N x) l hA hl)
    (row_sum_le_extension_mass (omittedBody w) w A b N x R v (pairT (kernelMask A b N l) (validityData A b N x)) ?_)
  ipra_enter [hr] with [hNull] using [validityData]
  let A' := Syn.shift A; let b' := Syn.shift b; let N' := Syn.shift N; let x' := Syn.shift x
  let R' := Syn.shift R; let v' := Syn.shift v; let l' := Syn.shift l
  have hm := kernel_mask_at A' b' N' l' (var 0) hr
  refine .orE (eq_or_ne (rowDot A' N' l' (var 0)) qzero) ?_ ?_
  · ipra_branch hz with [hm]
    have off := (congrMonus (.eqRefl one) (hm.eqTrans (eqb_of_eq hz))).eqTrans (monus_self _)
    exact le_congr ((omitted_body_at w (validityData A' b' N' x') (kernelMask A' b' N' l') (var 0)).eqTrans
      ((congrMul (.eqRefl _) off).eqTrans (mul_zero _))).eqSymm (.eqRefl _) (zero_le _)
  · ipra_branch hnz with [hNull, hm]
    have allow := row_extension_bit_of_visible A' (digitRows b' R' v') R' N' (var 0) l' hNull
      (by ipra_enter [heq] with [hnz]; exact .impE hnz ((row_dot_vector A' N' l' (var 0)).eqTrans heq))
    have on := (congrMonus (.eqRefl one) (hm.eqTrans (eqb_of_ne hnz))).eqTrans (monus_zero _)
    exact le_congr ((omitted_body_at w (validityData A' b' N' x') (kernelMask A' b' N' l') (var 0)).eqTrans
      ((congrMul (.eqRefl _) on).eqTrans (Common.mul_one_right _))).eqSymm
      ((congrMul (.eqRefl _) allow).eqTrans (Common.mul_one_right _)).eqSymm (le_refl _)

/-- Every shorter prefix has extension mass at least the first weighted support minimum. -/
theorem omega_one_le_extension_mass_of_short (w : PTm 2) (A b N x R v : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hR : Γ ⊢[PRAAx] lt R N) :
    Γ ⊢[PRAAx] le (omega w A b N one (validityData A b N x))
      (extensionRowMass w A b N x R v) := by
  refine .exE (short_selection_has_nonzero_null A b N R v hR) ?_
  ipra_step [hw] with [hA] using [validityData]
  exact omega_one_le_extension_mass_of_null w _ _ _ _ _ _ (var 0) hA hw.andE₂.andE₂ hw.andE₂.andE₁

private def constantCut (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  omega w (fstT (sndT (sndT d))) (fstT d) (fstT (sndT d)) one d

private theorem constant_cut_at (w : PTm 2) (A b N x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (constantCut w) R (pairT b (pairT b (validityData A b N x))) ≐
      omega w A b N one (validityData A b N x) := by
  let d := validityData A b N x
  let input := pairT b (pairT b d)
  have outer : Γ ⊢[PRAAx] sndT input ≐ pairT b d := snd_pair b _
  have data := (congrSnd outer).eqTrans (snd_pair b d)
  have cols := (congrSnd data).eqTrans (snd_pair b (pairT N (pairT A x)))
  have tail := (congrSnd cols).eqTrans (snd_pair N (pairT A x))
  change Γ ⊢[PRAAx] Syn.subst ![R, input] (constantCut w) ≐ _
  simp only [constantCut, subst_omega, subst_sndT, subst_fstT, Syn.subst_var, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  ipra_congr (omega w (var 0) (var 1) (var 2) one (var 3) : PTm 4)
    with [(congrFst tail).eqTrans (fst_pair _ _), (congrFst data).eqTrans (fst_pair _ _),
      (congrFst cols).eqTrans (fst_pair _ _), data] using [subst_omega]

/-- Using the first cut at each depth gives a uniform support bound for the actual minors. -/
theorem omega_one_power_le_terminal_support (w : PTm 2) (A b N x : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (pw (omega w A b N one (validityData A b N x)) N)
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) := by
  have rowBounds : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rowMassLower w (constantCut w) (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0)) := by
    ipra_enter [hr] with [hA]
    unfold rowMassLower
    ipra_enter [_hv] with [hA, hr] using [validityData]
    exact le_congr (constant_cut_at w _ _ _ _ _).eqSymm (.eqRefl _)
      (omega_one_le_extension_mass_of_short w _ _ _ _ _ (var 0) hA hr)
  have product : Γ ⊢[PRAAx] ap2 (prodF (constantCut w)) N (pairT b (pairT b (validityData A b N x))) ≐
      pw (omega w A b N one (validityData A b N x)) N := by
    refine prod_const_of _ _ _ _ ?_
    ipra_enter [_hi] using [validityData]
    exact constant_cut_at w _ _ _ _ (var 0)
  exact le_congr product (.eqRefl _) (path_extension_product_bound w (constantCut w) A b N x hb
    (extension_bounds_of_row_mass_lower w (constantCut w) A b N x hb rowBounds))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportLower
