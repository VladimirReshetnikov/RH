import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightConcat
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# The step of the margin propagation at a mesh point off the real axis

Notation of `RealSegmentMargin`: `cm(i, x)` the mesh points (an arbitrary program `cm : PTm 2`),
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` the untwisted list of the
model, `Σ_u(z) = rootSum L z`, and

    `positivityStage cm q J k kp h Gn Gd i x`:   `Re (h·Σ_u(cm(i, x))) ≤ Gn/Gd`.

On the real axis `SegmentPositivityStage.stage_of_model` obtains it from the one-sided bound
`re Σ_u ≤ re Σ_t + Num/Den` and a step `h` that is a nonnegative real. Here the input is the bound
of the modulus `|Σ_u(z)| ≤ N/D` (the conclusion format of `VerticalCentreBound.centre_two_sided`,
`VerticalCentreModel.centre_two_sided_explicit`) and the step is an arbitrary Gaussian rational
with `|h| ≤ A/E` (`VerticalBoundAbstract.step_of_bound`): no sign of the step and no separate bound
of the twisted root sum is used at this point (it is inside `N/D`).

As in `SegmentPositivityStage`, the identification of the model with the mesh is two equations of
terms, hypotheses `eRu`, `ez`:

    `Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,     `z ≐ cm(i, x)`.

## Results (arbitrary terms, arbitrary context)

* `mesh_bound_of_model`: `|Σ_u(cm(i, x))| ≤ N/D` from `|rootSum Ru z| ≤ N/D`, `eRu`, `ez`: the
  statement `bounded (rootSum L (length L) (inst2 cm i x)) N D`;
* `mesh_bound_weaken`: the same with any `N'/D' ≥ N/D` (for a bound independent of the index);
* `stage_of_bound`: `|Σ_u(cm(i, x))| ≤ N/D`, `|h| ≤ A/E` give
  `positivityStage cm q J k kp h (A·N) (E·D) i x`;
* `stage_weaken`: `positivityStage` is monotone in the bound;
* `stage_of_model`: **`positivityStage cm q J k kp h (A·N) (E·D) i x` from `|rootSum Ru z| ≤ N/D`,
  `|h| ≤ A/E`, `eRu`, `ez`** (the off-axis `SegmentPositivityStage.stage_of_model`);
* `stage_of_model_weak`: the same with any `Gn/Gd ≥ (A/E)·(N/D)` (cleared:
  `A·N·Gd ≤ Gn·(E·D)`);
* `stage_of_centre`: `stage_of_model` composed with `VerticalCentreBound.centre_two_sided`:
  `Gn/Gd = (A/E)·(Bt + (polarRadius/(e·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl)`.

Not proved here (explicit hypotheses): the bound of the modulus of the root sum (in
`stage_of_centre`: the hypotheses of `centre_two_sided`), the bound of the step, the two equations
`eRu`, `ez`, positivity of the denominators.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open RationalValueBounds (upper upper_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open FarRightConcat (root_sum_congr)
open FarRightSums (untwistedRoots)
open RealSegmentMargin (positivityStage)
open VerticalBoundAbstract (step_of_bound twoSidedNum twoSidedDen)
open VerticalCentreBound (centre_two_sided centre_two_sided_den)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The bound at the mesh point -/

/-- **The bound of the modulus of the root sum at the mesh point** from the bound at the last
centre `z ≐ cm(i, x)` for the list `Ru ≐ L`. -/
theorem mesh_bound_of_model (cm : PTm 2) (q J k kp Ru z N D i x : PTm n)
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 cm i x)
    (bound : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) z) N D) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
        (inst2 cm i x)) N D :=
  bound_congr (root_sum_congr eRu (congrFst eRu) ez) (.eqRefl _) (.eqRefl _) bound

/-- The same with any larger bound `N'/D' ≥ N/D`. -/
theorem mesh_bound_weaken (cm : PTm 2) (q J k kp Ru z N D N' D' i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hN : Γ ⊢[PRAAx] le (N*D') (N'*D))
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 cm i x)
    (bound : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) z) N D) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
        (inst2 cm i x)) N' D' :=
  bounded_radius_mono _ N D N' D' hD hD' hN
    (mesh_bound_of_model cm q J k kp Ru z N D i x eRu ez bound)

/-! ### The positivity stage for a step in any direction -/

/-- **The positivity stage from the bound of the modulus at the mesh point**, for any Gaussian
rational step `h` with `|h| ≤ A/E`. -/
theorem stage_of_bound (cm : PTm 2) (q J k kp h N D A E i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E)
    (bound : Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
        (inst2 cm i x)) N D) :
    Γ ⊢[PRAAx] positivityStage cm q J k kp h (A*N) (E*D) i x :=
  step_of_bound h _ N D A E hD hE hh bound

/-- **The positivity stage is monotone in the bound.** -/
theorem stage_weaken (cm : PTm 2) (q J k kp h Gn Gd Gn' Gd' i x : PTm n)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le (Gn*Gd') (Gn'*Gd))
    (st : Γ ⊢[PRAAx] positivityStage cm q J k kp h Gn Gd i x) :
    Γ ⊢[PRAAx] positivityStage cm q J k kp h Gn' Gd' i x :=
  upper_mono _ _ Gn Gd Gn' Gd' hGd st hG

/-- **The positivity stage from the two-sided bound of the model at the last centre of a
continuation that ends at the mesh point**, for a step in any direction. `bound` is the conclusion
format of `VerticalCentreBound.centre_two_sided`. -/
theorem stage_of_model (cm : PTm 2) (q J k kp h Ru z N D A E i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E)
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 cm i x)
    (bound : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) z) N D) :
    Γ ⊢[PRAAx] positivityStage cm q J k kp h (A*N) (E*D) i x :=
  stage_of_bound cm q J k kp h N D A E i x hD hE hh
    (mesh_bound_of_model cm q J k kp Ru z N D i x eRu ez bound)

/-- The same with any `Gn/Gd ≥ (A/E)·(N/D)`. -/
theorem stage_of_model_weak (cm : PTm 2) (q J k kp h Ru z N D A E Gn Gd i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hG : Γ ⊢[PRAAx] le (A*N*Gd) (Gn*(E*D)))
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] z ≐ inst2 cm i x)
    (bound : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) z) N D) :
    Γ ⊢[PRAAx] positivityStage cm q J k kp h Gn Gd i x :=
  stage_weaken cm q J k kp h (A*N) (E*D) Gn Gd i x (positive_product _ _ hE hD) hG
    (stage_of_model cm q J k kp h Ru z N D A E i x hD hE hh eRu ez bound)

/-! ### The stage from the values at the last centre -/

/-- **The positivity stage at a mesh point off the real axis from the values at the last centre
of a continuation that ends there**: `centre_two_sided` and `stage_of_model`. The mesh data are
`cm`, `qm`, `Jm`, `km`, `kp`, the step is `h` with `|h| ≤ Ah/Eh`; the centre is `c ≐ cm(i, x)`. -/
theorem stage_of_centre (cm : PTm 2) (qm Jm km kp h Ah Eh i x : PTm n)
    (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    -- the step and the identification with the mesh
    (hEh : Γ ⊢[PRAAx] le one Eh) (hh : Γ ⊢[PRAAx] bounded h Ah Eh)
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots qm Jm km) (PrincipalTaylorSplit.roots qm Jm kp))
    (ez : Γ ⊢[PRAAx] c ≐ inst2 cm i x)
    -- the continuation
    (hBw : Γ ⊢[PRAAx] le one Bwd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] positivityStage cm qm Jm km kp h
      (Ah*twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) kl kv Bcn Bcd Btn Btd)
      (Eh*twoSidedDen Bwd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd) i x :=
  stage_of_model cm qm Jm km kp h Ru c _ _ Ah Eh i x
    (centre_two_sided_den Bwd E1d ll Bpd Bmd e J d kl Bcd Btd hBw hE1 hll hBp hBm he hJ hkl hBc hBt)
    hEh hh eRu ez
    (centre_two_sided W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm e F Mw J Bwn Bwd E1n E1d ll
      ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd hBw window agree hE1 hBp hBm headPos headNeg hll hld
      lamLower he hF hJ hc far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hkl hkv hBc
      explicitPart weightLower hBt twisted)

#print axioms mesh_bound_of_model
#print axioms mesh_bound_weaken
#print axioms stage_of_bound
#print axioms stage_weaken
#print axioms stage_of_model
#print axioms stage_of_model_weak
#print axioms stage_of_centre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreStep
