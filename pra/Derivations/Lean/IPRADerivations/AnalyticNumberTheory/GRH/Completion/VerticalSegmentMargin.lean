import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentSchema
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentChoice

/-!
# The margin of the untwisted tables on a vertical segment above a point of the real segment

The product table `P = characterTable q J k kp` of all `count q + 1` scheduled tables of the
characters modulo `q`, on the vertical meshes of `VerticalSegmentMesh`:
`c(i, x) = vertPoint J S a₁ (i, x)`, the chart point of `σ + (i/S)·√−1`, `σ = a₁/S`, and its
mirror image `mirrorPoint J S a₁ (i, x)`. The steps are `upStep S = −√−1/S`,
`downStep S = √−1/S` (`A/E = 1/S`), the radius of the caps is `1/8` (`Dc = 8`), the cap is
`M = charCap q J`; the mesh has `Nm ≤ U·S` steps (height at most `U`).

The geometry (`VerticalSegmentVertex`): with `d = 2·a₁ − S` the mesh stays in the disks of the
caps iff `4·Nm² + d² + 2·d·S ≤ 4·d·S·anchor J`, i.e.
`(Nm/S)² ≤ (σ − 1/2)·(2·anchor J − σ − 1/2)`. This is the hypothesis `room`; it fails for
`σ = 1/2`.

* `unit_step_margin`: `RealSegmentMargin.character_margin_floor` for ANY mesh program `c` with
  the radii of the real segment (`pointSchema c h (16·(8·anchor J − 4)) (8·anchor J − 4)`) and
  ANY step with `|h| ≤ 1/S` (`Dc = 8`, `A = 1`, `E = S`): from `|P(c(0, x))| ≥ a/D`,
  `positivitySchema` and the inequalities between the constants, `|P(c(j, x))| ≥ a/(D·2·2^jj)`
  for every `j ≤ Nm`;
* `unit_step_margin_explicit`: the same with the constants chosen (`VerticalSegmentChoice`):
  the one-sided bound in the form `G/S` (`Gn = G`, `Gd = S`), `S = 2·t·(G+1)`,
  `512·(U·(M^(count q + 1)·D·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`, the precision of the splits at
  least `(count q + 1)·Ee`. For every `j ≤ Nm`:

      `|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))`      (`4^(U·(G+1)) = 2^(2·(U·(G+1)))`);

* `vertical_margin`, `mirror_margin`: the two vertical meshes, with the ONE input schema
  `VerticalSegmentSchema.twoSidedSchema` (for every `i < Nm`: the margins at all `j ≤ i` give
  `|rootSum (untwistedRoots q J k ++ PrincipalTaylorSplit.roots q J kp) (c(i, x))| ≤ N/Dn`) and
  any natural `G ≥ N/Dn`;
* `vertical_margin_of_real`, `mirror_margin_of_real`: the start margin is a hypothesis `foot`
  in exactly the conclusion format of `RealSegmentCut.real_segment_margin_explicit` at the
  index `j₀` of a real mesh `meshPoint J S₀ a₀` (`|P| ≥ a/(D₀·2·4^(Gr+1))`), for a vertical mesh
  `m` times finer (`S = S₀·m`, `a₁ = (a₀ ∸ j₀)·m`). The start denominator is the program
  `footDen D₀ Gr = D₀·2·4^(Gr+1)`, and for every `j ≤ Nm`:

      `|P(c(j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, `550 ≤ k`, the success tag of the
principal split, positivity of the constants, `1 ≤ U`, the shape of the mesh (`eS`, `ht`,
`Nm ≤ U·S`, `2·a₁ = S + d`, `a₁ ≤ 4·S`), the `room`, the start margin (resp. the margin `foot`
on the real mesh and the two equations of the foot), the constant
`B ≥ D·2·2^jj·M^(count q)`, the bounds of the precision `Ek` of the splits (`2B ≤ Ek`,
`(count q + 1)·Ee ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`), `1 ≤ Dn`, `N ≤ G·Dn`, and
`twoSidedSchema`: the bound of the modulus of the root sum of the untwisted list of the model at
the points of the vertical mesh, which is the analytic input (domination off the real axis).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyTable (value_congr)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive pointSchema)
open RealSegmentVertex (fit_nonprincipal fit_principal)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema character_margin_floor)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive choice_step_size choice_rate
  choice_half_rate)
open VerticalSegmentVertex (upStep downStep up_step_bounded down_step_bounded)
open VerticalSegmentMesh (vertPoint mirrorPoint vert_foot mirror_foot_at vert_schema mirror_schema)
open VerticalSegmentSchema (twoSidedSchema positivity_up positivity_down)
open VerticalSegmentChoice (tall_factor_positive tall_steps tall_loss)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Any mesh with the radii of the real segment and a step of modulus at most `1/S` -/

/-- **The margin of the product of all tables along a mesh with steps of modulus at most `1/S`**
in the disks of the real segment, from the start margin and the one-sided bound of the root
sum. -/
theorem unit_step_margin (c : PTm 2) (q J k kp a D Gn Gd B Ek S : PTm 1)
    (h Nm x j t jj : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (h16 : Γ ⊢[PRAAx] le (num 16) (inst1 S x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (hh : Γ ⊢[PRAAx] bounded h one (inst1 S x))
    (points : Γ ⊢[PRAAx] pointSchema c h (num 16*monus (num 8*anchor (inst1 J x)) (num 4))
      (monus (num 8*anchor (inst1 J x)) (num 4)) Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c zero x)) (inst1 a x) (inst1 D x))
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
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn Gd)
        (transferDen S Ek Gd) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek Gd) S) q J k kp h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c j x)) (inst1 a x) (inst1 D x*(two*pw two jj)) := by
  have e8 : inst1 (num 8 : PTm 1) x = num 8 := by simp [inst1]
  have e1 : inst1 (one : PTm 1) x = one := by simp [inst1]
  exact character_margin_floor c q J k kp a D Gn Gd (num 8) one S B Ek h
    (num 16*monus (num 8*anchor (inst1 J x)) (num 4))
    (monus (num 8*anchor (inst1 J x)) (num 4)) Nm x j t jj hj hq hk hsp
    (by rw [e8]; exact Common.one_le_succ (num 7)) hS (by rw [e1]; exact le_refl one) hD hGd hEk hB
    ha (by rw [e1]; exact hh)
    (by rw [e8, e1]; exact le_congr (by ipra_ring) (.eqRefl _) h16)
    (by rw [e8]; exact fit_nonprincipal _) (by rw [e8]; exact fit_principal _)
    (Common.monus_le_self _ _) points start hEk1 hEk2 hBfloor small
    hNm (by rw [e1]; exact hrate) (by rw [e1]; exact hG) (by rw [e8, e1]; exact loss) pos

/-- `1 ≤ S` for the explicit mesh. -/
theorem explicit_mesh_positive (q J D Gn S : PTm 1) (x t U : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t) :
    Γ ⊢[PRAAx] le one (inst1 S x) :=
  choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS
    (choice_factor_positive _ t
      (tall_factor_positive U _ hU
        (Common.one_le_mul _ _
          (Common.one_le_mul _ _ (pw_one_le (cap_positive (inst1 q x) (inst1 J x)) _) hD)
          (pw_one_le Common.one_le_two _))) ht)

/-- **The margin along a mesh of height `U` with the mesh chosen explicitly**:
`|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` at every mesh point, for `S = 2·t·(G+1)`,
`512·(U·(M^(count q + 1)·D·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`. -/
theorem unit_step_margin_explicit (c : PTm 2) (q J k kp a D Gn B Ek S : PTm 1)
    (h Nm x j t U : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hh : Γ ⊢[PRAAx] bounded h one (inst1 S x))
    (points : Γ ⊢[PRAAx] pointSchema c h (num 16*monus (num 8*anchor (inst1 J x)) (num 4))
      (monus (num 8*anchor (inst1 J x)) (num 4)) Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp h (inst1 Gn x) (inst1 S x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (pw_one_le (cap_positive (inst1 q x) (inst1 J x)) _) hD)
      (pw_one_le Common.one_le_two _)
  have hUX := tall_factor_positive U _ hU hX
  have ht1 := choice_factor_positive _ t hUX ht
  have hS := choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS ht1
  exact unit_step_margin c q J k kp a D Gn S B Ek S h Nm x j t (two*(U*succ (inst1 Gn x))) hj hq
    hk hsp hS (choice_step_size (inst1 Gn x) (inst1 S x) _ t eS hUX ht) hD hS hEk hB ha hh points
    start hEk1 hEk2 hBfloor small (tall_steps (inst1 Gn x) (inst1 S x) t Nm U eS hNmS)
    (choice_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS ht1 hEk hEkN)
    (choice_half_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS hEkN)
    (tall_loss (inst1 Gn x) (inst1 S x) _ (inst1 D x) (inst1 a x) Nm t _ U eS ha hNmS ht) pos

/-! ### The two vertical meshes -/

/-- **The margin on the vertical mesh going up**, from the margin at its foot and the two-sided
bound of the root sum of the untwisted list of the model:
`|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` for every `j ≤ Nm`. -/
theorem vertical_margin (q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x j t U d N Dn : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS := explicit_mesh_positive q J D Gn S x t U hD hU eS ht
  exact unit_step_margin_explicit (vertPoint J S a1) q J k kp a D Gn B Ek S (upStep (inst1 S x))
    Nm x j t U hj hq hk hsp hD hEk hB ha hU eS ht hNmS (up_step_bounded _ hS)
    (vert_schema J S a1 Nm x d hS ed hr room) start hEk1 hEk2 hBfloor small hEkN
    (positivity_up _ _ _ q J k kp hDn hS hN bounds)

/-- **The margin on the vertical mesh going down.** -/
theorem mirror_margin (q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x j t U d N Dn : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS := explicit_mesh_positive q J D Gn S x t U hD hU eS ht
  exact unit_step_margin_explicit (mirrorPoint J S a1) q J k kp a D Gn B Ek S
    (downStep (inst1 S x)) Nm x j t U hj hq hk hsp hD hEk hB ha hU eS ht hNmS
    (down_step_bounded _ hS) (mirror_schema J S a1 Nm x d hS ed hr room) start hEk1 hEk2 hBfloor
    small hEkN (positivity_down _ _ _ q J k kp hDn hS hN bounds)

/-! ### The foot on the real mesh -/

/-- The denominator `D₀·2·4^(Gr+1)` of the margin of
`RealSegmentCut.real_segment_margin_explicit`, as a program of the datum. -/
def footDen (D0 Gr : PTm 1) : PTm 1 := D0*(two*pw two (two*succ Gr))

theorem foot_den_at (D0 Gr : PTm 1) (x : PTm n) :
    inst1 (footDen D0 Gr) x = inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))) := by
  simp [footDen, inst1]

theorem foot_den_positive (D0 Gr : PTm 1) (x : PTm n) (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) :
    Γ ⊢[PRAAx] le one (inst1 (footDen D0 Gr) x) := by
  rw [foot_den_at]
  exact Common.one_le_mul _ _ hD
    (Common.one_le_mul _ _ Common.one_le_two (pw_one_le Common.one_le_two _))

/-- **The margin on the vertical mesh going up from a point of the real mesh.** `foot` is the
conclusion of `RealSegmentCut.real_segment_margin_explicit` at the index `j₀` of the real mesh
`meshPoint J S₀ a₀`; the vertical mesh is `m` times finer. For every `j ≤ Nm`:
`|P(c(j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`. -/
theorem vertical_margin_of_real (q J k kp a D0 Gr Gn B Ek S a1 S0 a0 : PTm 1)
    (Nm x j t U d N Dn j0 m : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x)) (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (foot : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) j0 x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have e := foot_den_at (n := n) D0 Gr x
  have res := vertical_margin q J k kp a (footDen D0 Gr) Gn B Ek S a1 Nm x j t U d N Dn hj hq hk
    hsp (foot_den_positive D0 Gr x hD) hEk hB ha hU eS (by rw [e]; exact ht) hNmS ed hr room
    (by rw [e]
        exact lower_congr
          (value_congr (.eqRefl _) (vert_foot J S a1 S0 a0 j0 m x hS0 hm eSm ea).eqSymm)
          (.eqRefl _) (.eqRefl _) foot)
    hEk1 hEk2 (by rw [e]; exact hBfloor) small hEkN hDn hN bounds
  rw [e] at res
  exact res

/-- **The margin on the vertical mesh going down from a point of the real mesh.** -/
theorem mirror_margin_of_real (q J k kp a D0 Gr Gn B Ek S a1 S0 a0 : PTm 1)
    (Nm x j t U d N Dn j0 m : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x)) (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (foot : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) j0 x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have e := foot_den_at (n := n) D0 Gr x
  have hS : Γ ⊢[PRAAx] le one (inst1 S x) :=
    explicit_mesh_positive q J (footDen D0 Gr) Gn S x t U (foot_den_positive D0 Gr x hD) hU eS
      (by rw [e]; exact ht)
  have res := mirror_margin q J k kp a (footDen D0 Gr) Gn B Ek S a1 Nm x j t U d N Dn hj hq hk
    hsp (foot_den_positive D0 Gr x hD) hEk hB ha hU eS (by rw [e]; exact ht) hNmS ed hr room
    (by rw [e]
        exact lower_congr
          (value_congr (.eqRefl _)
            ((mirror_foot_at J S a1 x hS).eqTrans
              (vert_foot J S a1 S0 a0 j0 m x hS0 hm eSm ea)).eqSymm)
          (.eqRefl _) (.eqRefl _) foot)
    hEk1 hEk2 (by rw [e]; exact hBfloor) small hEkN hDn hN bounds
  rw [e] at res
  exact res

#print axioms unit_step_margin
#print axioms unit_step_margin_explicit
#print axioms vertical_margin
#print axioms mirror_margin
#print axioms vertical_margin_of_real
#print axioms mirror_margin_of_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentMargin
