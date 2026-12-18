import IPRADerivations.Algebra.FiniteSeries.MapTaylorForm
import IPRADerivations.Algebra.FiniteSeries.GapSeriesReduced
import IPRADerivations.Foundations.SequenceImageCompose

/-! # Taylor values at forms lifted by a section

A linear form acts by its coefficients through the product of the algebra, so
it depends on each coefficient only through its reduction
(`linear_form_of_reduction`, `network_form_of_reduction`).

Let `g` be a coefficient homomorphism and `ψ` a map with `g ∘ ψ` the
reduction. For a matrix `U` over the target, the matrix of images of `U` under
`ψ` is a matrix over the source whose rows map under `g` to the reduced rows
of `U`. So the image of a Taylor value at a form of the lifted matrix is the
evaluation of the image coefficients at the form of `U` itself
(`map_taylor_section_form`). No assumption that the entries of `U` are reduced
is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray subst_imageArray image_array_entry
  composedAs subst_composedAs composed_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable [Coefficients]

/-- The action of a coefficient on a series depends only on the reduction of the coefficient. -/
theorem jet_act_of_reduction (q F R S N C Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F one C) Z ≐ jetAct q F R S N C Z := by
  apply sequence_congr_bounded jetActBody jetActBody
  ipra_enter [hi] with [hq] using [subst_jetActData,subst_coeffScale,subst_jetAct]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  exact (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans (one_product _ _ _ _ _ _ hq)

/-- A linear form depends only on the reductions of its coefficients. -/
theorem linear_form_of_reduction (q F R S N t A B V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (red : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      entry (Syn.shift B) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] linearForm q F R S N t B V ≐ linearForm q F R S N t A V := by
  refine jet_sum_congr formBody formBody _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_formData]
  refine (form_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (form_at _ _ _ _ _ _ _ _).eqSymm)
  exact (jet_act_congr _ _ _ _ _ (red.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (jet_act_of_reduction _ _ _ _ _ _ _ hq)

/-- A linear form in the packed variables depends only on the reductions of its matrix row. -/
theorem network_form_of_reduction (p I R S d L M M₂ h j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (red : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift (entry M₂ j)) (var 0) ≐
        coeffScale (Syn.shift p) (Syn.shift I) one (entry (Syn.shift (entry M h)) (var 0)))) :
    Γ ⊢[PRAAx] networkForm p I R S d L M₂ j ≐ networkForm p I R S d L M h :=
  linear_form_of_reduction p I R S (wordLength d L) L (entry M h) (entry M₂ j) _ hp red

variable [CoordinateCoefficients]

/-- The projection body is scaling by one. -/
theorem project_body_scale (p I A : PTm n) :
    Γ ⊢[PRAAx] inst2 projectBody A (pairT p I) ≐ coeffScale p I one A := by
  have e := project_body (Γ := Γ) p I A
  unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums.scalarVector at e
  rw [← CoordinateCoefficients.coordinate_scale] at e
  exact e

omit [Coefficients] [CoordinateCoefficients] in
/-- A row of the array of images under `ψ` maps under `g` to the row of the array of
reductions. -/
theorem section_row_image (g ψ : PTm 2) (p J y z L U W i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i W)
    (sect : Γ ⊢[PRAAx] composedAs g ψ projectBody y z (pairT p J)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 g (entry (Syn.shift (entry (imageArray ψ U z W L) i)) (var 0)) (Syn.shift y) ≐
        entry (Syn.shift (entry (imageArray projectBody U (pairT p J) W L) i)) (var 0)) := by
  ipra_enter [ht] with [hi,sect] using [subst_imageArray,subst_composedAs]
  refine (congrInst2 g (image_array_entry ψ hi ht) (.eqRefl _)).eqTrans ?_
  exact (composed_at g ψ projectBody _ sect).eqTrans (image_array_entry projectBody hi ht).eqSymm

/-- A row of the array of reductions consists of the reductions of the row. -/
theorem projected_row_reduction (p J L U W i : PTm n) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift (entry (imageArray projectBody U (pairT p J) W L) i)) (var 0) ≐
        coeffScale (Syn.shift p) (Syn.shift J) one (entry (Syn.shift (entry U i)) (var 0))) := by
  ipra_enter [ht] with [hi] using [subst_imageArray,subst_coeffScale]
  exact (image_array_entry projectBody hi ht).eqTrans (project_body_scale _ _ _)

variable [MonicCoefficients]

/-- The image of the Taylor value of `f` at the form whose row is the image under a section `ψ`
of the row `i` of `U` is the evaluation of the image coefficients `A` at the form of `U`. -/
theorem map_taylor_section_form (g ψ f : PTm 2) (q F R S p J r t y z d L U W i x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom g q F R S p J r t y) (hi : Γ ⊢[PRAAx] lt i W)
    (sect : Γ ⊢[PRAAx] composedAs g ψ projectBody y z (pairT p J))
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y) ≐ entry (Syn.shift A) (var 0))) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y
        (taylorAt f q F R S (wordLength d L) (succ d)
          (networkForm q F R S d L (imageArray ψ U z W L) i) x) ≐
      evalJet p J r t d (wordLength d L) (networkForm p J r t d L U i) A :=
  (map_taylor_network_form g f q F R S p J r t y d L (imageArray ψ U z W L)
    (imageArray projectBody U (pairT p J) W L) i i x A hq hp hF hR hJ hr hom
    (section_row_image g ψ p J y z L U W i hi sect) coeff).eqTrans
    (eval_jet_congr p J r t d (wordLength d L)
      (network_form_of_reduction p J r t d L U (imageArray projectBody U (pairT p J) W L) i i
        (le_trans Common.one_le_two hp) (projected_row_reduction p J L U W i hi)) (.eqRefl _))

#print axioms jet_act_of_reduction
#print axioms linear_form_of_reduction
#print axioms network_form_of_reduction
#print axioms project_body_scale
#print axioms section_row_image
#print axioms projected_row_reduction
#print axioms map_taylor_section_form

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
