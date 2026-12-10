import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentStart

/-!
# The margin of the untwisted tables on the real segment from just below `1` to the cut

The product table `P = characterTable q J k kp` of all `count q + 1` scheduled tables of the
characters modulo `q`, on the mesh `c(i, x) = meshPoint J S a₀ (i, x)` of the real axis
(`RealSegmentMesh`): the chart points of the real points `(a₀ − i)/S`, `i ≤ Nm`, with
`S + 2·Nm ≤ 2·a₀` (all points have real part at least `1/2`) and `a₀ ≤ 4·S`. The step is
`h = radiusPoint 1 S` (`A/E = 1/S`), the radius of the caps is `1/8`, the cap is
`M = charCap q J`.

* `mesh_start_margin`: for `S = (N+1)·r`, `a₀ = N·r` the first mesh point is the chart point of
  `1 − 1/(N+1)` and `|P(c(0, x))| ≥ 2/((8·denominator q)^(count q)·8q)` there, for the stages of
  `RealSegmentStart.family_start`;
* `real_segment_margin`: from a start margin `|P(c(0, x))| ≥ a/D`, the ONE schema
  `RealSegmentMargin.positivitySchema` (for every `i < Nm`: the margins at all `j ≤ i` give
  `Re (h·rootSum (untwistedRoots q J k ++ PrincipalTaylorSplit.roots q J kp) (c(i, x))) ≤ Gn/Gd`),
  and the inequalities between the constants of `RealSegmentMargin.character_margin_floor`
  specialised to the mesh (`Dc = 8`, `A = 1`, `E = S`), for every `j ≤ Nm`:

      `|P(c(j, x))| ≥ a/(D·2·2^jj)`;

* `real_segment_margin_explicit`: the mesh chosen explicitly. With the one-sided bound in the
  form `G₀/S` (`Gn = G₀`, `Gd = S`), `S = 2·t·(G₀+1)`,
  `512·M^(count q + 1)·D·4^(G₀+1) ≤ t`, `Nm ≤ S`, and the precision of the splits at least
  `(count q + 1)·Ee`, all inequalities hold (`RealSegmentChoice`) and for every `j ≤ Nm`:

      `|P(c(j, x))| ≥ a/(D·2·4^(G₀+1))`     (`4^(G₀+1) = 2^(2·(G₀+1))`).

  The constant does not depend on the stages, on the mesh, or on `Nm`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, `550 ≤ k`, the success tag of the
principal split (`CountedDiskPrincipalSplitCenter.report_split_success` at the report stages),
positivity of the constants, the shape of the mesh, the start margin (given by
`mesh_start_margin`), the constant `B ≥ D·2·2^jj·M^(count q)`, the lower bounds of the precision
`Ek` of the splits (`2B ≤ Ek`, `(count q + 1)·Ee ≤ Ek`) and its upper bounds by the stages
(`Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`), and `positivitySchema`: the one-sided bound of the root sum
of the untwisted list of the model at the mesh points, which is the positivity input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentCut

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalAxisMargin (denominator radiusDenominator)
open RetainedTaylorEvaluationName (clock)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyTable (value_congr)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open KappaLinkCollar (marginIndex belowOne)
open RealSegmentVertex (fit_nonprincipal fit_principal)
open RealSegmentMesh (meshPoint mesh_start mesh_schema step_bounded)
open RealSegmentStart (family_start)
open RealSegmentMargin (closeNum positivitySchema character_margin_floor)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive choice_step_size choice_steps
  choice_rate choice_half_rate choice_loss)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The start margin at the first mesh point**, the chart point of `1 − 1/(N+1)`. -/
theorem mesh_start_margin (J S a0 : PTm 1) (q k L N r x : PTm n)
    (hr : Γ ⊢[PRAAx] le one r)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ succ N*r) (ea : Γ ⊢[PRAAx] inst1 a0 x ≐ N*r)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q (inst1 J x)) (succ N))
    (hfarP : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q (inst1 J x)) (succ N))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q (inst1 J x))) (succ k)) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k (reportSplitStage q (inst1 J x) L))
        (inst2 (meshPoint J S a0) zero x))
      (one*two) (pw (num 8*denominator q) (count q)*(num 8*q)) :=
  lower_congr (value_congr (.eqRefl _) (mesh_start J S a0 N r x hr eS ea).eqSymm) (.eqRefl _)
    (.eqRefl _) (family_start q (inst1 J x) k L N hq hL hN hfar hfarP hk)

/-- **The margin of the product of all tables on the real mesh**, from the start margin and the
one-sided bound of the root sum of the untwisted list of the model. -/
theorem real_segment_margin (q J k kp a D Gn Gd B Ek S a0 : PTm 1) (Nm x j t jj : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (h16 : Γ ⊢[PRAAx] le (num 16) (inst1 S x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hNm : Γ ⊢[PRAAx] le Nm (t*jj))
    (hrate : Γ ⊢[PRAAx] lt
      (one*(succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 S x*inst1 Ek x))
      (inst1 S x*inst1 Ek x*inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le
      (two*(t*(one*(succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 S x*inst1 Ek x))))
      (inst1 S x*inst1 Ek x*inst1 Gd x))
    (loss : Γ ⊢[PRAAx] le
      (Nm*(num 8*(num 8*num 8*
        pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x))))*(one*one))*inst1 D x*
        (two*pw two jj))
      (inst1 a x*(inst1 S x*inst1 S x)))
    (pos : Γ ⊢[PRAAx] positivitySchema (meshPoint J S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn Gd)
        (transferDen S Ek Gd) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek Gd) S) q J k kp (radiusPoint one (inst1 S x)) (inst1 Gn x)
      (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x) (inst1 D x*(two*pw two jj)) := by
  have e8 : inst1 (num 8 : PTm 1) x = num 8 := by simp [inst1]
  have e1 : inst1 (one : PTm 1) x = one := by simp [inst1]
  exact character_margin_floor (meshPoint J S a0) q J k kp a D Gn Gd (num 8) one S B Ek
    (radiusPoint one (inst1 S x)) (num 16*monus (num 8*anchor (inst1 J x)) (num 4))
    (monus (num 8*anchor (inst1 J x)) (num 4)) Nm x j t jj hj hq hk hsp
    (by rw [e8]; exact Common.one_le_succ (num 7)) hS (by rw [e1]; exact le_refl one) hD hGd hEk hB
    ha (by rw [e1]; exact step_bounded _ hS)
    (by rw [e8, e1]; exact le_congr (by ipra_ring) (.eqRefl _) h16)
    (by rw [e8]; exact fit_nonprincipal _) (by rw [e8]; exact fit_principal _)
    (Common.monus_le_self _ _) (mesh_schema J S a0 Nm x hS cut hr) start hEk1 hEk2 hBfloor small
    hNm (by rw [e1]; exact hrate) (by rw [e1]; exact hG) (by rw [e8, e1]; exact loss) pos

/-- **The margin on the real mesh with the mesh chosen explicitly**:
`|P(c(j, x))| ≥ a/(D·2·4^(G₀+1))` at every mesh point, for `S = 2·t·(G₀+1)`,
`512·M^(count q + 1)·D·4^(G₀+1) ≤ t`, `Nm ≤ S`. -/
theorem real_segment_margin_explicit (q J k kp a D Gn B Ek S a0 : PTm 1) (Nm x j t : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (pos : Γ ⊢[PRAAx] positivitySchema (meshPoint J S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp (radiusPoint one (inst1 S x)) (inst1 Gn x)
      (inst1 S x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) := by
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x))) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (pw_one_le (cap_positive (inst1 q x) (inst1 J x)) _) hD)
      (pw_one_le Common.one_le_two _)
  have ht1 := choice_factor_positive _ t hX ht
  have hS := choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS ht1
  exact real_segment_margin q J k kp a D Gn S B Ek S a0 Nm x j t (two*succ (inst1 Gn x)) hj hq hk
    hsp hS (choice_step_size (inst1 Gn x) (inst1 S x) _ t eS hX ht) hD hS hEk hB ha cut hr start
    hEk1 hEk2 hBfloor small (choice_steps (inst1 Gn x) (inst1 S x) t Nm eS hNmS)
    (choice_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS ht1 hEk hEkN)
    (choice_half_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS hEkN)
    (choice_loss (inst1 Gn x) (inst1 S x) _ (inst1 D x) (inst1 a x) Nm t _ eS ha hNmS ht) pos

#print axioms mesh_start_margin
#print axioms real_segment_margin
#print axioms real_segment_margin_explicit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentCut
