import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostSchedule

/-!
# The untwisted Mellin quadrature against the class sum, within `2^{-m}`

`MellinBridgeClassSum.mellin_against_class_sum` compares `(count q + 1)·Q` (`Q` the untwisted
prime Mellin quadrature at the cutoff `T = E^W`) with `I·(Σ_{o<count q} −P_o'/P_o(s) + principal
prefix at X)` within `e₁/d₁ + e₂/d₂ + e₃/d₃ + e₄/d₄`. This module chooses the free parameters as
programs and shows that the total error is at most `2^{-m}` (each `eᵢ/dᵢ ≤ 2^{-(m+2)}`).

The choices (`bl = binaryLength`, `c(q) = columnPrecision q 0`, `rowBound` from
`MellinCostRow`):

* the tail level `t = tailLevel q b m = bl(tailError q b) + m + 2`;
* the Mellin cutoff base `E`: any `E ≥ quadratureError·2^{m+2}` and `E ≥ 2^{2t}`, any `W ≥ b`;
* the requested precision `r`: any `r ≥ precisionLevel q b E W m`, which is the sum of
  `bl(bridgeCap q b E^W)`, `bl(classCap q b)`, `c(q)`, `t`, `bl E` and `m + 3`, where
  `bridgeCap q b T = T·(bl T·(count q+1))·(b⁴·(T·rowBound T + 2))` bounds the bridge error
  numerator (`MellinCostRow.cost_sum_bound`) and `classCap q b = b⁴·3·(count q + 1)`;
* the column precision `s' = columnLevel q r b = headPrecision r b − c(q)`.

Results:

* `bridge_error_small` (item e₂): `bridgeError q a b j H T·2^{m+2} ≤ 2^p` whenever
  `p ≥ bl(bridgeCap q b T) + m + 2` (here `p = headPrecision r b ≥ r`).
* `class_error_small` (item e₄): `classError q b X r s'·2^{m+2} ≤ 2^r·2^{s'}`; the count term is
  paid by `r`, the term `3X·bl X/2^{s'}` by `2^{s'}·2^{c(q)} = 2^p ≥ 2^r·X·bl X`
  (`MellinCostSchedule.head_precision_pays`).
* e₃ is paid by `t` (`MellinCostSchedule.pays`), e₁ by `E ≥ quadratureError·2^{m+2}` and
  `sourceMass ≥ 1`; the cutoff conditions `hTt`, `hXt` of the tail
  (`MellinCostSchedule.power_cutoff_large`, `head_cutoff_large`), the column condition `hcol`
  (`column_fits`) and the precision bound `paidE : E ≤ 2^p` are derived.
* `chain_small`: four errors each at most `2^{-(m+2)}` chain to at most `2^{-m}`.
* `mellin_against_class_sum_small`: under these choices,

      dist((count q + 1)·Q, I·(Σ_o −P_o'/P_o(s) + principal prefix at X)) ≤ 2^{-m}.

Not proved here (explicit hypotheses of `mellin_against_class_sum_small`): the hypotheses of the
quadrature on the grid `g` at the chosen `E`, `W` (`hR`, `zeroOffset`, `hready`, `cover`,
`gridPaid`), the matching of the Mellin data with the point and the source (`hP`, `hZ`, `hB`,
`twist`, `modulus`, `mesh`, `horizon`, `hT`), the Taylor stage `hk`, and the conditions on the
point (`hq`, `hb`, `ha`, `h3`, `hj`, `hH`, `hWb`). The quantity `quadratureError g BM q x`
depends on the grid through `mass g x`; whether a grid exists whose `gridPaid` holds at an `E`
above it is not addressed. The twist and the principal column remain as in
`MellinBridgeClassSum`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostSmall

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (chainNum chainDen quadratureError bridgeError tailError classError
  mellin_against_class_sum)
open MellinBridgePower (mellinPoint atomFactor)
open MellinCostRow (rowBound cost_sum_bound)
open MellinCostSchedule (pays head_precision_later head_precision_pays head_cutoff_large power_cutoff_large
  column_fits column_unit)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimePrimitive (ready mass)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedCharacterColumnCancellation (columnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The parameter programs -/

/-- The tail level `t`: `e₃/d₃ ≤ 2^{-(m+2)}`. -/
def tailLevel (q b m : PTm n) : PTm n := binaryLength (tailError q b)+(m+two)

/-- A bound of the numerator of the bridge error at the cutoff `T`. -/
def bridgeCap (q b T : PTm n) : PTm n :=
  T*((binaryLength T*succ (count q))*((b*b*(b*b))*(T*rowBound T+two)))

/-- The constant of the class error: `b⁴·3·(count q + 1)`. -/
def classCap (q b : PTm n) : PTm n := (b*b*(b*b))*(succ (count q)*num 3)

/-- The lower bound of the requested precision `r`. -/
def precisionLevel (q b E W m : PTm n) : PTm n :=
  binaryLength (bridgeCap q b (pw E W))+(binaryLength (classCap q b)+(columnPrecision q zero+
    (tailLevel q b m+(binaryLength E+succ (m+two)))))

/-- The column precision `s' = headPrecision r b − columnPrecision q 0`. -/
def columnLevel (q r b : PTm n) : PTm n := monus (headPrecision r b) (columnPrecision q zero)

theorem level_bridge (q b E W m : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (bridgeCap q b (pw E W))+(m+two)) (precisionLevel q b E W m) :=
  add_le_add₂ (le_refl _) (le_trans (le_succ_self (m+two)) (le_trans (le_add_left _ (binaryLength E))
    (le_trans (le_add_left _ (tailLevel q b m)) (le_trans (le_add_left _ (columnPrecision q zero))
      (le_add_left _ (binaryLength (classCap q b)))))))

theorem level_class (q b E W m : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (classCap q b)+(columnPrecision q zero+succ (m+two))) (precisionLevel q b E W m) :=
  le_trans (add_le_add₂ (le_refl _) (add_le_add₂ (le_refl _)
    (le_trans (le_add_left _ (binaryLength E)) (le_add_left _ (tailLevel q b m)))))
    (le_add_left _ (binaryLength (bridgeCap q b (pw E W))))

theorem level_tail (q b E W m : PTm n) : Γ ⊢[PRAAx] le (tailLevel q b m) (precisionLevel q b E W m) :=
  le_trans (le_add_right _ _) (le_trans (le_add_left _ (columnPrecision q zero))
    (le_trans (le_add_left _ (binaryLength (classCap q b))) (le_add_left _ (binaryLength (bridgeCap q b (pw E W))))))

theorem level_mass (q b E W m : PTm n) : Γ ⊢[PRAAx] le (binaryLength E) (precisionLevel q b E W m) :=
  le_trans (le_add_right _ _) (le_trans (le_add_left _ (tailLevel q b m)) (le_trans (le_add_left _ (columnPrecision q zero))
    (le_trans (le_add_left _ (binaryLength (classCap q b))) (le_add_left _ (binaryLength (bridgeCap q b (pw E W)))))))

/-! ### The four errors -/

/-- **Bridge error.** `bridgeError·2^{m+2} ≤ 2^p` once `p ≥ bl(bridgeCap q b T) + m + 2`. -/
theorem bridge_error_small (q a b j H T m p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hp : Γ ⊢[PRAAx] le (binaryLength (bridgeCap q b T)+(m+two)) p) :
    Γ ⊢[PRAAx] le (bridgeError q a b j H T*unit (m+two)) (unit p) := by
  have c := cost_sum_bound T a b j (b*H) b hb hb h3
  have e : Γ ⊢[PRAAx] le (bridgeError q a b j H T) (bridgeCap q b T) :=
    mul_le_mul_left T (mul_le_mul_left _ (mul_le_mul_left _ (add_le_add_right two c)))
  exact le_trans (mul_le_mul_right _ e) (le_trans (pays _ _) (unit_monotone hp))

/-- **Class error.** At `s' = columnLevel q r b`, `classError·2^{m+2} ≤ 2^r·2^{s'}` once
`r ≥ bl(classCap q b) + c(q) + m + 3`. -/
theorem class_error_small (q b r m : PTm n)
    (hr : Γ ⊢[PRAAx] le (binaryLength (classCap q b)+(columnPrecision q zero+succ (m+two))) r) :
    Γ ⊢[PRAAx] le (classError q b (headCutoff r b) r (columnLevel q r b)*unit (m+two))
      (unit r*unit (columnLevel q r b)) := by
  let p := headPrecision r b
  let X := headCutoff r b
  let c := columnPrecision q zero
  let s' := columnLevel q r b
  let U := unit (m+two)
  let V := unit (succ (m+two))
  have hcr : Γ ⊢[PRAAx] le c r := le_trans (le_trans (le_add_right c (succ (m+two))) (le_add_left _ _)) hr
  have hcp : Γ ⊢[PRAAx] le c p := le_trans hcr (head_precision_later r b)
  have hV : Γ ⊢[PRAAx] V ≐ U*two := pw_succ two (m+two)
  have hA : Γ ⊢[PRAAx] le ((classCap q b*V)*unit c) (unit r) := by
    have e1 := mul_le_mul_right (unit c) (pays (Γ := Γ) (classCap q b) (succ (m+two)))
    have e2 : Γ ⊢[PRAAx] le ((binaryLength (classCap q b)+succ (m+two))+c) r :=
      le_congr (by ipra_ring) (.eqRefl _) hr
    exact le_trans e1 (le_congr (pw_add two _ _) (.eqRefl _) (unit_monotone e2))
  have c1 : Γ ⊢[PRAAx] le (((b*b*(b*b))*(count q*num 3))*(U*two)) (unit r) := by
    have h0 : Γ ⊢[PRAAx] le ((b*b*(b*b))*(count q*num 3)) (classCap q b) :=
      mul_le_mul_left _ (mul_le_mul_right (num 3) (le_succ_self (count q)))
    have h1 : Γ ⊢[PRAAx] le (((b*b*(b*b))*(count q*num 3))*V) ((classCap q b*V)*unit c) :=
      le_trans (mul_le_mul_right V h0)
        (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (unit_positive c)))
    exact le_congr (congrMul (.eqRefl _) hV) (.eqRefl _) (le_trans h1 hA)
  have c2 : Γ ⊢[PRAAx] le (((b*b*(b*b))*(X*(binaryLength X*num 3)))*(U*two)) (unit s') := by
    have h0 : Γ ⊢[PRAAx] le ((b*b*(b*b))*num 3) (classCap q b) :=
      mul_le_mul_left _ (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (num 3) (Common.one_le_succ (count q))))
    have h1 : Γ ⊢[PRAAx] le ((((b*b*(b*b))*num 3)*V)*unit c) (unit r) :=
      le_trans (mul_le_mul_right (unit c) (mul_le_mul_right V h0)) hA
    have h2 : Γ ⊢[PRAAx] le (((((b*b*(b*b))*num 3)*V)*unit c)*(X*binaryLength X)) (unit p) :=
      le_trans (mul_le_mul_right _ h1) (head_precision_pays r b)
    have eq : Γ ⊢[PRAAx] ((((b*b*(b*b))*num 3)*V)*unit c)*(X*binaryLength X) ≐
        unit c*(((b*b*(b*b))*(X*(binaryLength X*num 3)))*(U*two)) :=
      (congrMul (congrMul (congrMul (.eqRefl _) hV) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)
    have h3 : Γ ⊢[PRAAx] le (unit c*(((b*b*(b*b))*(X*(binaryLength X*num 3)))*(U*two))) (unit c*unit s') :=
      le_congr eq (column_unit q p hcp).eqSymm h2
    exact Common.mul_cancel_le (unit_positive c) h3
  have total := add_le_add₂ (mul_le_mul_right (unit s') c1) (mul_le_mul_right (unit r) c2)
  have eL : Γ ⊢[PRAAx] two*(classError q b X r s'*U) ≐
      ((b*b*(b*b))*(count q*num 3))*(U*two)*unit s'+((b*b*(b*b))*(X*(binaryLength X*num 3)))*(U*two)*unit r := by
    unfold classError
    ipra_ring
  have eR : Γ ⊢[PRAAx] unit r*unit s'+unit s'*unit r ≐ two*(unit r*unit s') := by ipra_ring
  exact Common.mul_cancel_le Common.one_le_two (le_congr eL.eqSymm eR total)

/-- **Chaining.** Four errors each at most `2^{-(m+2)}` give at most `2^{-m}`. -/
theorem chain_small (m e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄ : PTm n)
    (h₁ : Γ ⊢[PRAAx] le (e₁*unit (m+two)) d₁) (h₂ : Γ ⊢[PRAAx] le (e₂*unit (m+two)) d₂)
    (h₃ : Γ ⊢[PRAAx] le (e₃*unit (m+two)) d₃) (h₄ : Γ ⊢[PRAAx] le (e₄*unit (m+two)) d₄) :
    Γ ⊢[PRAAx] le (chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄*unit m) (one*chainDen d₁ d₂ d₃ d₄) := by
  have t₁ := mul_le_mul_right (d₂*d₃*d₄) h₁
  have t₂ := mul_le_mul_right (d₁*d₃*d₄) h₂
  have t₃ := mul_le_mul_right (d₁*d₂*d₄) h₃
  have t₄ := mul_le_mul_right (d₁*d₂*d₃) h₄
  have S := add_le_add₂ (add_le_add₂ (add_le_add₂ t₁ t₂) t₃) t₄
  have hU : Γ ⊢[PRAAx] unit (m+two) ≐ unit m*num 4 :=
    (pw_add two m two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
  have e : Γ ⊢[PRAAx] (e₁*unit (m+two))*(d₂*d₃*d₄)+(e₂*unit (m+two))*(d₁*d₃*d₄)+
      (e₃*unit (m+two))*(d₁*d₂*d₄)+(e₄*unit (m+two))*(d₁*d₂*d₃) ≐
      chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄*unit (m+two) := by
    unfold chainNum
    ipra_ring
  have eL := e.eqTrans ((congrMul (.eqRefl _) hU).eqTrans
    (by ipra_ring : Γ ⊢[PRAAx] chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄*(unit m*num 4) ≐
      num 4*(chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄*unit m)))
  have eR : Γ ⊢[PRAAx] d₁*(d₂*d₃*d₄)+d₂*(d₁*d₃*d₄)+d₃*(d₁*d₂*d₄)+d₄*(d₁*d₂*d₃) ≐
      num 4*(one*chainDen d₁ d₂ d₃ d₄) := by
    unfold chainDen
    ipra_ring
  exact Common.mul_cancel_le (Common.one_le_succ (num 3)) (le_congr eL eR S)

/-! ### The combined statement -/

/-- **The untwisted Mellin quadrature against the logarithmic derivatives right of one, within
`2^{-m}`.** -/
theorem mellin_against_class_sum_small (g : Grid) (pM zM BM : PTm 1)
    (r q J k a b H j R E W x m : PTm n)
    -- the point and the Taylor stage
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    -- the parameter choices
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit (m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*tailLevel q b m)) E)
    (hWb : Γ ⊢[PRAAx] le b W)
    (hr : Γ ⊢[PRAAx] le (precisionLevel q b E W m) r)
    -- the Mellin quadrature (`finite_strict_right_dirichlet`)
    (hR : Γ ⊢[PRAAx] le one R)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    -- matching the Mellin data with the point and the class sum
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ zero)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*pw E W)
      (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qadd (characterSum q J k (centeredVertex J b H a j)) (eulerPrefix q p K p a b j (b*H) b X zero)))
      one (unit m) := by
  intro p K X I
  let t := tailLevel q b m
  let s' := columnLevel q r b
  let c := columnPrecision q zero
  have hpr : Γ ⊢[PRAAx] le r p := head_precision_later r b
  have lB := le_trans (level_bridge q b E W m) hr
  have lC := le_trans (level_class q b E W m) hr
  have lT : Γ ⊢[PRAAx] le t r := le_trans (level_tail q b E W m) hr
  have lE := le_trans (level_mass q b E W m) hr
  have hcr : Γ ⊢[PRAAx] le c r :=
    le_trans (le_trans (le_add_right c (succ (m+two))) (le_add_left _ _)) lC
  -- the derived hypotheses of `mellin_against_class_sum`
  have hE : Γ ⊢[PRAAx] le one E := le_trans (unit_positive _) hEt
  have hW : Γ ⊢[PRAAx] le one W := le_trans hb hWb
  have paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)) :=
    le_congr (.eqRefl _) (congrAp2 powF hP.eqSymm (.eqRefl two))
      (le_trans (binary_length_correct E).andE₁ (unit_monotone (le_trans lE hpr)))
  have hcol : Γ ⊢[PRAAx] le (columnPrecision q s') (headPrecision r b) := column_fits q p (le_trans hcr hpr)
  have hTt : Γ ⊢[PRAAx] le (cutoff (RawCharacterFractionalLogWeight.stride one b) t) (pw E W) :=
    power_cutoff_large E W b t hWb hEt
  have hXt : Γ ⊢[PRAAx] le (cutoff (RawCharacterFractionalLogWeight.stride one b) t) (headCutoff r b) :=
    head_cutoff_large r b t hb lT
  have main := mellin_against_class_sum g pM zM BM r q J k a b H j s' R E W x t hq hb ha h3 hj hH hk hcol
    hE hW hR paidE zeroOffset hready cover gridPaid hP hZ hB hWb twist modulus mesh horizon hT hTt hXt
  -- the four errors
  have h₁ : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit (m+two)) (sourceMass g.source x*E) :=
    le_trans hEm (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E (source_mass_positive _ x)))
  have h₂ : Γ ⊢[PRAAx] le (bridgeError q a b j H (pw E W)*unit (m+two)) (unit p) :=
    bridge_error_small q a b j H (pw E W) m p hb h3 (le_trans lB hpr)
  have h₃ : Γ ⊢[PRAAx] le (tailError q b*unit (m+two)) (unit t) := pays _ _
  have h₄ : Γ ⊢[PRAAx] le (classError q b X r s'*unit (m+two)) (unit r*unit s') :=
    class_error_small q b r m lC
  have hS1 : Γ ⊢[PRAAx] le one (sourceMass g.source x*E) := positive_product _ _ (source_mass_positive _ x) hE
  have hden : Γ ⊢[PRAAx] le one (chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit r*unit s')) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t))
      (positive_product _ _ (unit_positive r) (unit_positive s'))
  exact distance_radius_mono _ _ _ _ _ _ hden (unit_positive m) (chain_small m _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄) main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostSmall
