import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerWindowSummand

/-!
# The tail of the scheduled class sum times the kernel, over an empty window

Notation of `PrimeWindowTowerTransferSplit`, `PrimeWindowTowerExponentCut` and
`PrimeWindowTowerWindowSummand`. The schedule at `(M, e, J, H, N, g, ρ)` has the mesh `1/b`,
`b = 2^β`, the precision `P` and the cutoff `cutoffX`; the kernel is
`Q = kernelTable p l d (circleCutoff p l d T)`; the point `w` of the unit circle has
`Re w ≥ X/Us` (`deepRight X Us w`), and `a = realIndex X b w` is the real index of the vertex next
to `1 + w/X`.

* `farAnchor b V = b + ⌊b/V⌋` and `windowAnchor b = 3·⌊b/4⌋`: the two anchors. `far_anchor_le`,
  `far_anchor_gap`: `1 + 1/(2·V) ≤ farAnchor/b ≤ 1 + 1/V` for `2·V ≤ b`. `window_anchor_eq`:
  `4·windowAnchor b = 3·b` for `b = 2^β ≥ 4`.
* `clock_pays_terms`: `cutoffX·binaryLength cutoffX ≤ 2^Ks` and `clock_pays_kernel`:
  `kernelCap ≤ 2^Ks` at the root clock `Ks` of the schedule. The first pays for the rounding unit
  of every one of the `cutoffX` weights.
* `class_tail_bound`: if no prime `p ≡ 1 (mod M^e)` lies in `[L, 2^W·L]`, then

      |classTail(a, j)·Q(w)| ≤ tailCap (M^e) Us = 9·(count(M^e) + 1)·(16·(2·Us)² + 398),

  where the tail runs over `L < t ≤ cutoffX`.
* `displaced_tail_bound`: the same bound for `(z' - c)·classTail(a, j)·Q(w)`, with the vertex `z'`.

The remaining hypotheses are inequalities between the parameters:

    4·(p + 2·d) ≤ X·d,    l·X·logBottom c₀ L ≤ d·logTop c₀ L,    2·X² + 4 ≤ W,    4 ≤ X,
    2^W ≤ L,  2^W·L ≤ 2^B,    B ≤ 2·Us,    6·B + 4 ≤ circleRadius p l d,    2·Us ≤ b,
    kernelCap²·(4 + 4·3^R + 1) + (3^R + 1) + 1 ≤ 2^T,    T ≤ P.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowTail

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open RawCharacterDyadicRate (gap)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeWindowSupplyDecision (intervalEmpty)
open PrimeWindowTowerContourFunction (circlePoint circle_point_near)
open PrimeWindowTowerExponentCut
open PrimeWindowTowerExponentOrder (index_condition)
open PrimeWindowTowerExponentReading (logBottom logTop)
open PrimeWindowTowerHeadSchedule (scheduled_root_clock)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius unit_product)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerScheduleClassSum (beta cap clockFloorK cutoffX delta precision
  precision_increment)
open PrimeWindowTowerTailSummand (ceilWeight ceil_weight_absorbed)
open PrimeWindowTowerTransferRounding
open PrimeWindowTowerTransferSplit (classData classTail)
open PrimeWindowTowerTransferVertex (deepRight deep_sign real_index_gt rounded_vertex_gap)
open PrimeWindowTowerWindowPowers (length_below)
open PrimeWindowTowerWindowSummand (tail_bound)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The anchors -/

/-- The anchor `1 + 1/V`, rounded down to the mesh `1/b`. -/
def farAnchor (b V : PTm n) : PTm n := b+quo b V

/-- The anchor `3/4` on the mesh `1/b`. -/
def windowAnchor (b : PTm n) : PTm n := num 3*quo b (num 4)

theorem far_anchor_le (b V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le (farAnchor b V*V) (b*succ V) := by
  have h := Division.mul_quo_le (x := b) (Common.pos_of_one_le hV)
  unfold farAnchor
  ipra_le sl h

theorem far_anchor_gap (b V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le (two*V) b) :
    Γ ⊢[PRAAx] gap (two*V) (farAnchor b V) b := by
  have dm := div_mod_at (x := b) (Common.pos_of_one_le hV)
  refine .andI (le_add_right _ _) ?_
  unfold farAnchor
  ipra_le 2*sl dm.andE₂+2+sl hb with 2*natEq dm.andE₁

/-- `4·⌊2^β/4⌋ = 2^β` for `2^β ≥ 4`. -/
theorem window_anchor_eq (β : PTm n) (hβ : Γ ⊢[PRAAx] le (num 4) (unit β)) :
    Γ ⊢[PRAAx] num 4*windowAnchor (unit β) ≐ num 3*unit β := by
  have two_le : Γ ⊢[PRAAx] le two β := by
    refine .orE (lt_or_le β two) ?_ Prf.hyp0
    have small : (lt β two::Γ) ⊢[PRAAx] le (unit β) two :=
      le_congr (.eqRefl _) (pw_one two) (unit_monotone (Order.le_of_lt_succ Prf.hyp0))
    have strict : (lt β two::Γ) ⊢[PRAAx] le (succ (unit β)) (num 4) := by
      ipra_le sl small+1
    exact le_lt_absurd _ hβ.wk strict
  let γ := monus β two
  have split : Γ ⊢[PRAAx] unit β ≐ num 4*unit γ :=
    (congrAp2 powF (eq_add_of_le two_le) (.eqRefl two)).eqTrans
      ((pw_add two two γ).eqTrans (congrMul PrimeWindowTowerScheduleTerms.unit_two (.eqRefl _)))
  have quarter : Γ ⊢[PRAAx] quo (unit β) (num 4) ≐ unit γ :=
    Division.quo_eq_mul (.eqRefl (succ (num 3))) split
  unfold windowAnchor
  ipra_lc 12*natEq quarter-3*natEq split

/-! ## The clock of the schedule -/

section Clock

variable (M e J H N g ρ a j : PTm n)

/-- The precision of the schedule is at most the root clock. -/
theorem precision_le_clock :
    Γ ⊢[PRAAx] le (precision M e J H N g ρ)
      (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) (precision M e J H N g ρ) a
        (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H) (unit (beta M e J N g ρ))) := by
  let P := precision M e J H N g ρ
  let b := unit (beta M e J N g ρ)
  have hb := unit_positive (Γ := Γ) (beta M e J N g ρ)
  have wide : Γ ⊢[PRAAx] le P (rawClock P b) :=
    le_trans
      (le_trans (le_congr (Common.mul_one_right P) (.eqRefl _) (mul_le_mul_left P hb))
        (le_succ_self (P*b))) (le_add_right _ _)
  exact le_trans wide (scheduled_root_clock M e J H N g ρ a j)

/-- **The clock pays one unit for every term of the class sum.** -/
theorem clock_pays_terms :
    Γ ⊢[PRAAx] le (cutoffX M e J N g ρ*binaryLength (cutoffX M e J N g ρ))
      (unit (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ)
        (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
        (unit (beta M e J N g ρ)))) := by
  let C := cap M e J N g ρ
  let D := delta M e J N g ρ
  have len : Γ ⊢[PRAAx] le (binaryLength (cutoffX M e J N g ρ)) C := length_below _ _ (le_refl _)
  have small : Γ ⊢[PRAAx] le C (unit D) := PrimeWindowTowerScheduleTerms.cap_le_step _ _ _ _
  have product : Γ ⊢[PRAAx] le (cutoffX M e J N g ρ*binaryLength (cutoffX M e J N g ρ))
      (unit (C+D)) :=
    le_congr (.eqRefl _) (pw_add two C D).eqSymm
      (mul_le_mul_left (cutoffX M e J N g ρ) (le_trans len small))
  have room : Γ ⊢[PRAAx] le (C+D) (precision M e J H N g ρ) :=
    le_trans (le_trans (le_add_right _ _) (le_add_left _ _)) (precision_increment M e J H N g ρ)
  exact le_trans product (unit_monotone (le_trans room (precision_le_clock M e J H N g ρ a j)))

/-- **The clock pays the kernel.** -/
theorem clock_pays_kernel (p l d T : PTm n)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T))
    (hTP : Γ ⊢[PRAAx] le T (precision M e J H N g ρ)) :
    Γ ⊢[PRAAx] le (kernelCap p l d)
      (unit (cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ)
        (precision M e J H N g ρ) a (unit (beta M e J N g ρ)) j (unit (beta M e J N g ρ)*H)
        (unit (beta M e J N g ρ)))) := by
  have hC : Γ ⊢[PRAAx] le one (kernelCap p l d) := pw_one_le (Common.one_le_succ (num 2)) _
  have small : Γ ⊢[PRAAx] le (kernelCap p l d) (pw two T) := by
    ipra_le sl pay+𝔞 (kernelCap p l d)*sl hC+
      𝔞 (kernelCap p l d)*𝔞 (kernelCap p l d)*(4+4*𝔞 (pw (num 3) (circleRadius p l d)))+
      (𝔞 (circleCap p l d)+1)
  exact le_trans small (unit_monotone (le_trans hTP (precision_le_clock M e J H N g ρ a j)))

end Clock

/-! ## The tail -/

/-- The bound for the tail of the class sum modulo `q` times the kernel. -/
def tailCap (q V : PTm n) : PTm n :=
  num 9*succ (count q)*(num 16*((two*V)*(two*V))+num 398)

section Tail

variable (M e J H N g ρ j X w Us W L B p l d T c₀ : PTm n)

/-- **The tail of the scheduled class sum times the kernel, over an empty window.** -/
theorem class_tail_bound (hq : Γ ⊢[PRAAx] le two (pw M e)) (hd : Γ ⊢[PRAAx] le one d)
    (hX : Γ ⊢[PRAAx] le (num 4) X) (hUs : Γ ⊢[PRAAx] le one Us)
    (hu : Γ ⊢[PRAAx] unitCircle w) (deep : Γ ⊢[PRAAx] deepRight X Us w)
    (mesh : Γ ⊢[PRAAx] le (num 4) (unit (beta M e J N g ρ)))
    (meshUs : Γ ⊢[PRAAx] le (two*Us) (unit (beta M e J N g ρ)))
    (empty : Γ ⊢[PRAAx] intervalEmpty (pw M e) L (pw two W*L))
    (hWL : Γ ⊢[PRAAx] le (pw two W) L) (hLB : Γ ⊢[PRAAx] le (pw two W*L) (pw two B))
    (hLX : Γ ⊢[PRAAx] le L (cutoffX M e J N g ρ))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (shift : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L))
    (hW : Γ ⊢[PRAAx] le (two*(X*X)+num 4) W) (hBV : Γ ⊢[PRAAx] le B (two*Us))
    (hR : Γ ⊢[PRAAx] le (num 6*B+num 4) (circleRadius p l d))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T))
    (hTP : Γ ⊢[PRAAx] le T (precision M e J H N g ρ)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (classTail M e J H N g ρ (realIndex X (unit (beta M e J N g ρ)) w) j L)
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      (tailCap (pw M e) Us) one := by
  let b := unit (beta M e J N g ρ)
  let P := precision M e J H N g ρ
  let a := realIndex X b w
  let K := cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ) P a b j (b*H) b
  let Z := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  let a₁ := farAnchor b Us
  let a₂ := windowAnchor b
  let t₁ := pw two W*L
  let v := P+GaussianRationalExponentialTail.cutoff (circleRadius p l d) T
  let A := kernelCap p l d*one+two*unit K
  have hb := unit_positive (Γ := Γ) (beta M e J N g ρ)
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans (Common.one_le_succ (num 3)) hX
  have hp2 : Γ ⊢[PRAAx] le one (pw two W) := pw_one_le Common.one_le_two W
  have hL : Γ ⊢[PRAAx] le one L := le_trans hp2 hWL
  have hL1 : Γ ⊢[PRAAx] le L t₁ := le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L hp2)
  have sign := deep_sign X Us w hUs deep
  have vertex := (rounded_vertex_gap X Us b w hX1 hUs deep).andE₂
  have above := real_index_gt X Us b w hX1 hUs deep
  have anchor₁ : Γ ⊢[PRAAx] le (a₁*Us) (b*succ Us) := far_anchor_le b Us hUs
  have quarter : Γ ⊢[PRAAx] num 4*a₂ ≐ num 3*b := window_anchor_eq _ mesh
  have anchor₂ : Γ ⊢[PRAAx] le (num 4*a₂) (num 3*b) := le_congr quarter.eqSymm (.eqRefl _) (le_refl _)
  have below₁ : Γ ⊢[PRAAx] le a₁ a := by
    apply Common.mul_cancel_le hUs
    ipra_le sl anchor₁+sl vertex
  have below₂ : Γ ⊢[PRAAx] le a₂ a := by
    apply Common.mul_cancel_le (Common.one_le_succ (num 3))
    ipra_le sl anchor₂+𝔞 b+4*sl above+4
  have large : Γ ⊢[PRAAx] le (pw two (num 8*X)) L := by
    have wide : Γ ⊢[PRAAx] le (num 8*X) W := by ipra_le sl hW+2*𝔞 X*sl hX+4
    exact le_trans (pw_le_pw_exp Common.one_le_two wide) hWL
  have hPv : Γ ⊢[PRAAx] le P v := le_add_right _ _
  have hcut : Γ ⊢[PRAAx] le (GaussianRationalExponentialTail.cutoff (circleRadius p l d) T) v :=
    le_add_left _ _
  have hK := scheduled_root_clock (Γ := Γ) M e J H N g ρ a j
  have unitW := unit_product w hu
  obtain ⟨f₁, f₂, f₃, f₄⟩ := far_cut_conditions p l d X w v t₁ b a₁ c₀ L B Us W hX1 hd hb hUs hL hu
    sign below₁ anchor₁ curvature shift hW (le_refl _) hLB hBV hR
  obtain ⟨g₁, g₂, g₃, g₄⟩ := window_cut_conditions p l d X w v L b a₂ c₀ L B hX1 hd hb hL hu sign
    below₂ anchor₂ curvature shift (le_refl _) large (le_trans hL1 hLB) hR
  have far : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K (displacement X b w a₁) b t₁) Z) A (unit K) :=
    ceil_weight_absorbed p l d T w P v K t₁ (displacement X b w a₁) b hd unitW (le_trans hL hL1) hb
      hTP hPv hK f₁ (index_condition _ T v _ _ _ hcut) f₂ f₃ f₄ pay
  have near : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K (displacement X b w a₂) b L) Z) A (unit K) :=
    ceil_weight_absorbed p l d T w P v K L (displacement X b w a₂) b hd unitW hL hb
      hTP hPv hK g₁ (index_condition _ T v _ _ _ hcut) g₂ g₃ g₄ pay
  have hA : Γ ⊢[PRAAx] le A (num 3*unit K) := by
    have h : Γ ⊢[PRAAx] le (kernelCap p l d) (unit K) :=
      clock_pays_kernel M e J H N g ρ a j p l d T pay hTP
    change Γ ⊢[PRAAx] le (kernelCap p l d*one+two*unit K) (num 3*unit K)
    ipra_le sl h
  exact tail_bound (pw M e) (PrimeWindowTowerScheduleClassSum.characterC M e J H N g ρ) P K P a b j
    (b*H) b L (cutoffX M e J N g ρ) (two*Us) t₁ L a₁ a₂ (displacement X b w a₁)
    (displacement X b w a₂) Z A hb hb hq (positive_product _ _ Common.one_le_two hUs) hL
    (le_trans hL hL1) (displacement_eq X b w a₁ below₁) (displacement_eq X b w a₂ below₂)
    (far_anchor_gap b Us hUs meshUs) quarter far near empty (le_succ_self L) hLX
    (clock_pays_terms M e J H N g ρ a j) hA

/-- The vertex next to a point of the circle is within `1` of the pole. -/
theorem vertex_displacement_unit (b : PTm n) (hX : Γ ⊢[PRAAx] le (num 4) X)
    (hb : Γ ⊢[PRAAx] le (num 4) b) (hH : Γ ⊢[PRAAx] le one H) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (qsub (roundedVertex J X b H w) (centeredVertex J one zero one zero)) one
      one := by
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans (Common.one_le_succ (num 3)) hX
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (Common.one_le_succ (num 3)) hb
  have tri := distance_triangle _ _ _ two b one X hb1 hX1 (rounded_vertex_near J X b H w hX1 hb1 hH hu)
    (circle_point_near J X w hX1 hu)
  have pay : Γ ⊢[PRAAx] le ((two*X+one*b)*one) (one*(b*X)) := by
    ipra_le sl hX*sl hb+2*sl hX+3*sl hb+4
  exact distance_radius_mono _ _ _ _ one one (positive_product _ _ hb1 hX1) (le_refl one) pay tri

/-- **The displacement of the vertex times the tail of the class sum times the kernel.** -/
theorem displaced_tail_bound (hH : Γ ⊢[PRAAx] le one H)
    (hq : Γ ⊢[PRAAx] le two (pw M e)) (hd : Γ ⊢[PRAAx] le one d)
    (hX : Γ ⊢[PRAAx] le (num 4) X) (hUs : Γ ⊢[PRAAx] le one Us)
    (hu : Γ ⊢[PRAAx] unitCircle w) (deep : Γ ⊢[PRAAx] deepRight X Us w)
    (mesh : Γ ⊢[PRAAx] le (num 4) (unit (beta M e J N g ρ)))
    (meshUs : Γ ⊢[PRAAx] le (two*Us) (unit (beta M e J N g ρ)))
    (empty : Γ ⊢[PRAAx] intervalEmpty (pw M e) L (pw two W*L))
    (hWL : Γ ⊢[PRAAx] le (pw two W) L) (hLB : Γ ⊢[PRAAx] le (pw two W*L) (pw two B))
    (hLX : Γ ⊢[PRAAx] le L (cutoffX M e J N g ρ))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (shift : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L))
    (hW : Γ ⊢[PRAAx] le (two*(X*X)+num 4) W) (hBV : Γ ⊢[PRAAx] le B (two*Us))
    (hR : Γ ⊢[PRAAx] le (num 6*B+num 4) (circleRadius p l d))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T))
    (hTP : Γ ⊢[PRAAx] le T (precision M e J H N g ρ)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (qmul
          (qsub (roundedVertex J X (unit (beta M e J N g ρ)) H w)
            (centeredVertex J one zero one zero))
          (classTail M e J H N g ρ (realIndex X (unit (beta M e J N g ρ)) w) j L))
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      (tailCap (pw M e) Us) one :=
  bound_congr (qmul_associative _ _ _).eqSymm (one_mul _) (one_mul one)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
      (vertex_displacement_unit J H X w (unit (beta M e J N g ρ)) hX mesh hH hu)
      (class_tail_bound M e J H N g ρ j X w Us W L B p l d T c₀ hq hd hX hUs hu deep mesh meshUs
        empty hWL hLB hLX curvature shift hW hBV hR pay hTP))

end Tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowTail
