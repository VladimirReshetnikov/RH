import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyFactor
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# The margin step for the product table of a family

Let `S_o = block inner outer y o`, `o < N`, be a family of tables (`MarginFamilyTable`) with the
common cap `|S_o(x + w)| ≤ M` on `|w| ≤ 1/Dc` about a canonical point `x`
(`MarginFamilyCap.capBlocks`), and let `P = familyProduct inner outer y N` be the product table,
of degree `degreeSum inner outer y N ≥ 1`. Let `|h| ≤ A/E` with `2·Dc·A ≤ E`.

* `family_margin_step`: if

      `|P(x)| ≥ a/D`     and     `Re (h·Σ_{o<N} S_o'(x)/S_o(x)) ≤ Gn/Gd ≤ 1`,

  then

      `|P(x − h)| ≥ (a·(Gd − Gn)·E² − 8·Dc²·M^N·A²·D·Gd)/(D·Gd·E²)`.

  This is `MarginStepTable.margin_step` for `P` with the cap `M^N`; the hypothesis is on the SUM of
  the logarithmic derivatives of the factors
  (`GaussianRationalFiniteSum.sum (familyLogBody inner) N (blockData outer y x)`). No margin of a
  single table is assumed: for `a ≥ 1` the floors of the factors follow from the margin of the
  product and the caps (`MarginFamilyFactor`), and for `a = 0` the statement is empty.
* `family_log_against_roots`: for a second family of lists `R_o = block innerR outer y o`: if
  `|S_o'(x)/S_o(x) − Σ_i 1/(x − R_{o,i})| ≤ Ee/Ek` for every `o < N` (`closeBlocks`), then the sum
  of the logarithmic derivatives is within `N·Ee/Ek` of the root sum of the concatenated list
  `fold innerR outer y N` (`FarRightConcat.root_sum_fold`).
* `family_margin_step_roots`: the margin step with the hypothesis
  `Re (h·Σ_{r ∈ fold innerR outer y N} 1/(x − r)) ≤ Gn/Gd`; the one-sided bound used for the tables
  is `(A·N·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)` (`MarginStepTable.log_bound_transfer`).

Not proved here (explicit hypotheses): `nonemptyBlocks`, the degree `≥ 1`, `canonical x`, the caps
`capBlocks`, positivity of `Dc`, `E`, `A`, `M`, `D`, `Gd`, `Ek`, the bound of the step, the margin
of the product, the upper bound of the real part, `Gn ≤ Gd` (in its transferred form for the root
sum), and the closeness `closeBlocks` of each table to its root list.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block fold
  subst_fold)
open RationalValueBounds (upper upper_congr)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open JoinNoGoOrder (lower_zero)
open FarRightConcat (blockData blockSumBody block_sum_at root_sum_fold)
open MarginStepTable (margin_step log_bound_transfer)
open MarginFamilyTable (familyProduct subst_familyProduct family_length degreeSum nonemptyBlocks)
open MarginFamilyCap (capBlocks family_cap)
open MarginFamilyLog (familyLogBody log_body_at)
open MarginFamilyFactor (family_log_of_margin)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- **The margin step for the product table of a family**, from a one-sided bound of the real
part of `h` times the sum of the logarithmic derivatives of the factors. -/
theorem family_margin_step (inner : PR 2) (outer y N x h Dc A E M a D Gn Gd : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer y N)
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner outer y N))
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le one M)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer y N x one Dc M)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) x) a D)
    (logb : Γ ⊢[PRAAx] upper
      (fstT (qmul h (GaussianRationalFiniteSum.sum (familyLogBody inner) N (blockData outer y x))))
      (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) (qsub x h))
      (monus (a * monus Gd Gn * (E*E)) (num 8*(Dc*Dc*pw M N)*(A*A)*(D*Gd))) (D*Gd*(E*E)) := by
  have hDen : Γ ⊢[PRAAx] le one (D*Gd*(E*E)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hGd) (Common.one_le_mul _ _ hE hE)
  refine .orE (zero_or_succ a) ?_ ?_
  · have h0 : ((a ≐ zero) :: Γ) ⊢[PRAAx] a ≐ zero := Prf.hyp0
    exact lower_congr (.eqRefl _)
      ((zero_monus _).eqSymm.eqTrans (congrMonus
        ((zero_mul _).eqSymm.eqTrans (congrMul
          ((zero_mul _).eqSymm.eqTrans (congrMul h0.eqSymm (.eqRefl _))) (.eqRefl _)))
        (.eqRefl _))) (.eqRefl _) (lower_zero _ _ hDen.wk)
  · have ha : ((a ≐ succ (pred a)) :: Γ) ⊢[PRAAx] le one a := Common.one_le_of_pos Prf.hyp0
    have ne' := ne.wk (ψ := a ≐ succ (pred a))
    have caps' := caps.wk (ψ := a ≐ succ (pred a))
    have hx' := hx.wk (ψ := a ≐ succ (pred a))
    have hDc' := hDc.wk (ψ := a ≐ succ (pred a))
    have hM' := hM.wk (ψ := a ≐ succ (pred a))
    have hD' := hD.wk (ψ := a ≐ succ (pred a))
    have low' := low.wk (ψ := a ≐ succ (pred a))
    have ident := family_log_of_margin inner outer y N x one Dc M a D ne' caps' hx' hDc' hM' ha
      hD' low'
    exact margin_step (familyProduct inner outer y N) (degreeSum inner outer y N) x h Dc A E
      (pw M N) a D Gn Gd (family_length inner outer y N) hd.wk hx' hDc' hE.wk hA.wk
      (pw_one_le hM' N) hh.wk hhalf.wk
      (family_cap inner outer y N x one Dc M N (le_refl N) ne' caps') hD' hGd.wk hG.wk low'
      (upper_congr (congrFst (qmul_congr (.eqRefl h) ident.eqSymm)) (.eqRefl _) (.eqRefl _)
        (.eqRefl _) logb.wk)

/-! ### The root sum of the concatenated list -/

/-- For every `o < N`: the logarithmic derivative of the table `o` at `x` is within `Ee/Ek` of
the root sum of the list `block innerR outer y o`. -/
def closeBlocks (inner innerR : PR 2) (outer y N x Ee Ek : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    distanceBounded
      (quotient (deriv (block inner (Syn.shift outer) (Syn.shift y) (var 0)) (Syn.shift x))
        (evaluate (block inner (Syn.shift outer) (Syn.shift y) (var 0)) (Syn.shift x)))
      (rootSum (block innerR (Syn.shift outer) (Syn.shift y) (var 0))
        (length (block innerR (Syn.shift outer) (Syn.shift y) (var 0))) (Syn.shift x))
      (Syn.shift Ee) (Syn.shift Ek))
ipra_subst closeBlocks [Syn.subst_shift, Syn.shift_subst]

theorem close_at (inner innerR : PR 2) (outer y N x Ee Ek o : PTm n)
    (h : Γ ⊢[PRAAx] closeBlocks inner innerR outer y N x Ee Ek) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (deriv (block inner outer y o) x) (evaluate (block inner outer y o) x))
      (rootSum (block innerR outer y o) (length (block innerR outer y o)) x) Ee Ek := by
  ipra_elim h at o with [ho] using [closeBlocks]

/-- **The sum of the logarithmic derivatives against the root sum of the concatenated list.** -/
theorem family_log_against_roots (inner innerR : PR 2) (outer y N x Ee Ek : PTm n)
    (hEk : Γ ⊢[PRAAx] le one Ek)
    (close : Γ ⊢[PRAAx] closeBlocks inner innerR outer y N x Ee Ek) :
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalFiniteSum.sum (familyLogBody inner) N (blockData outer y x))
      (rootSum (fold innerR outer y N) (length (fold innerR outer y N)) x) (N*Ee) Ek := by
  have terms : Γ ⊢[PRAAx] termsDistance (familyLogBody inner) (blockSumBody innerR) N
      (blockData outer y x) (blockData outer y x) Ee Ek := by
    unfold termsDistance
    ipra_enter [ho] with [close]
    exact distance_congr (log_body_at inner _ _ _ (var 0)).eqSymm
      (block_sum_at innerR _ _ _ (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
      (close_at inner innerR _ _ _ _ _ _ (var 0) close ho)
  exact distance_congr (.eqRefl _) (root_sum_fold innerR outer y x N).eqSymm (.eqRefl _)
    (.eqRefl _) (sum_distance _ _ N _ _ Ee Ek hEk terms)

/-- **The margin step from the root sum of the concatenated list.** -/
theorem family_margin_step_roots (inner innerR : PR 2)
    (outer y N x h Dc A E M a D Gn Gd Ee Ek : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer y N)
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner outer y N))
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le one A) (hM : Γ ⊢[PRAAx] le one M)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer y N x one Dc M)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd) (hEk : Γ ⊢[PRAAx] le one Ek)
    (hG : Γ ⊢[PRAAx] le (A*(N*Ee)*Gd+Gn*(E*Ek)) (E*Ek*Gd))
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) x) a D)
    (close : Γ ⊢[PRAAx] closeBlocks inner innerR outer y N x Ee Ek)
    (logR : Γ ⊢[PRAAx] upper
      (fstT (qmul h (rootSum (fold innerR outer y N) (length (fold innerR outer y N)) x)))
      (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) (qsub x h))
      (monus (a * monus (E*Ek*Gd) (A*(N*Ee)*Gd+Gn*(E*Ek)) * (E*E))
        (num 8*(Dc*Dc*pw M N)*(A*A)*(D*(E*Ek*Gd)))) (D*(E*Ek*Gd)*(E*E)) :=
  family_margin_step inner outer y N x h Dc A E M a D (A*(N*Ee)*Gd+Gn*(E*Ek)) (E*Ek*Gd) ne hd hx
    hDc hE hA hM hh hhalf caps hD
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd) hG low
    (log_bound_transfer h _ _ A E (N*Ee) Ek Gn Gd hE hEk hh
      (family_log_against_roots inner innerR outer y N x Ee Ek hEk close) logR)

#print axioms family_margin_step
#print axioms family_log_against_roots
#print axioms family_margin_step_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyStep
