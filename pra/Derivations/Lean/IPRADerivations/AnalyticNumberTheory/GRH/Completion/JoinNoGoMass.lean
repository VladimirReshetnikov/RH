import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid

/-!
# The mass of a split quadrature on a window of nodes

Notation of `AnchoredChainGrid`: the split weight of the node `i` is
`w_i = ρ_i(gd) · (1/a_i) · κ_i(gk)` (density and node `a_i` of the grid `gd` over its dyadic
denominator `b`, kernel of the grid `gk`), the argument `α_i` is that of `gk`, and the
displacement-one quadrature with unit phases is `S_M = ∑_(i<M) w_i E_(d+1)(α_i)`
(`sum (phaseBody unitPhase …) M ((d+1), y)`, the quantity bounded by
`FinitePolePilotBox.transform_bound`).

Proved here, for arbitrary terms:

* `node_floor`: one node `i < M`: `w_i E_(d+1)(α_i) ≥ 1/(b H K)` (and is a nonnegative real) when
  the density floor `JoinNoGoDensity.density_floor` applies at the node (`lowRoom`: `H, K ≥ 1`,
  `H b ≤ b + o`; `highRoom`: `2^w (b + o + M)^j ≤ H^w b^j`, `o` the offset of `gd`), the near row
  and the source of `gd` hold, the kernel of `gk` is at least `1/K`, and the argument is a
  nonnegative real;
* `split_mass`: on the whole window, `S_M ≥ M/(b H K)`.

The kernel floor `κ_i ≥ 1/K` is a hypothesis (`kernelFloor`, an explicit argument): it is a
statement about the sampled exponential `sample(q, a_i, b', J, W)` of the kernel at its clock `q`,
whose target is `(b'/a_i)^(J/W)`; no absolute lower bound of the sample is proved in the tree.

Not proved here: the kernel floor; nothing else is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction positive_prefix)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positiveTerms subst_positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density kernel argument argumentBody
  argument_body_at nearAt nearRows sourceReady subst_sourceReady)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shifted_entry)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open AnchoredChainGrid (splitWeight splitWeightBody split_weight_body_at split_positive_row)
open FinitePolePilotBox (phaseBody phase_at)
open JoinNoGoOrder (lower_radius lower_mono lower_exp_prefix lower_sum lowerTerms lower_term subst_lowerTerms)
open JoinNoGoDensity (density_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Programs -/

/-- The unit phase. -/
def unitPhase : PTm 2 := radiusPoint one one

theorem unit_phase_at (i x : PTm n) : inst2 unitPhase i x = radiusPoint one one := by
  simp [unitPhase, inst2, subst_radiusPoint]

/-- The kernel of the node `var 0` at the datum `var 1`. -/
def kernelBody (g : Grid) : PTm 2 := kernel g (var 0) (var 1)

theorem kernel_body_at (g : Grid) (i x : PTm n) : inst2 (kernelBody g) i x = kernel g i x := by
  simp [inst2,kernelBody,kernel,nodeDen,nodeNum,subst_scalarAt,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.data,PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

/-- **The kernel floor** on the window `M`: `κ_i ≥ 1/K` for every `i < M`. -/
abbrev kernelFloor (g : Grid) (M y K : PTm n) : Fm PTm n := lowerTerms (kernelBody g) M y one K

/-- `H, K ≥ 1` and `H b ≤ b + o`: the first node is at least `H b`. -/
def lowRoom (g : Grid) (H K y : PTm n) : Fm PTm n :=
  le one H ⋏ le one K ⋏ le (H*nodeDen g y) (nodeDen g y+scalarAt g.offset y)
ipra_subst lowRoom [nodeDen, subst_scalarAt]

/-- `2^w (b + o + M)^j ≤ H^w b^j`, `w = 2j + 2`: the last node of the window is small against `H`. -/
def highRoom (g : Grid) (M H y : PTm n) : Fm PTm n :=
  le (pw two (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*
      pw (nodeDen g y+(scalarAt g.offset y+M)) (scalarAt g.nearOrder y))
    (pw H (succ (scalarAt g.nearOrder y+succ (scalarAt g.nearOrder y)))*pw (nodeDen g y) (scalarAt g.nearOrder y))
ipra_subst highRoom [nodeDen, subst_scalarAt]

/-! ### One node -/

/-- **One node of the split quadrature at displacement one**: `w_i E_(d+1)(α_i) ≥ 1/(b H K)`. -/
theorem node_floor (gd gk : Grid) (i M d y H K : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hs : Γ ⊢[PRAAx] sourceReady gd y) (hn : Γ ⊢[PRAAx] nearAt gd i y)
    (low : Γ ⊢[PRAAx] lowRoom gd H K y) (high : Γ ⊢[PRAAx] highRoom gd M H y)
    (hk : Γ ⊢[PRAAx] lower (kernel gk i y) one K) (ha : Γ ⊢[PRAAx] positive (argument gk i y)) :
    Γ ⊢[PRAAx] positive (inst2 (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) i (pairT (succ d) y)) ⋏
      lower (inst2 (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) i (pairT (succ d) y)) one
        (nodeDen gd y*H*K) := by
  let b := nodeDen gd y
  let o := scalarAt gd.offset y
  let j := scalarAt gd.nearOrder y
  let w := succ (j+succ j)
  let a := nodeNum gd i y
  have hH : Γ ⊢[PRAAx] le one H := low.andE₁
  have hK : Γ ⊢[PRAAx] le one K := low.andE₂.andE₁
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hlow : Γ ⊢[PRAAx] le (H*b) a := le_trans low.andE₂.andE₂ (add_le_add_left b (le_add_right o i))
  have hai : Γ ⊢[PRAAx] le a (b+(o+M)) := add_le_add_left b (add_le_add_left o (le_of_lt hi))
  have hhigh : Γ ⊢[PRAAx] le (pw two w*pw a j) (pw H w*pw b j) :=
    le_trans (mul_le_mul_left (pw two w) (pw_le_pw j hai)) high
  have ha1 : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have hρ : Γ ⊢[PRAAx] lower (density gd i y) a (b*H) := density_floor gd i y H hH hs hn hlow hhigh
  have hJ : Γ ⊢[PRAAx] lower (radiusPoint one a) one a := lower_radius one a one a ha1 ha1 (by ipra_le 0)
  have hJκ := product_lower _ _ one a one K ha1 hK hJ hk
  have hbH : Γ ⊢[PRAAx] le one (b*H) := Common.one_le_mul _ _ hb hH
  have haK : Γ ⊢[PRAAx] le one (a*K) := Common.one_le_mul _ _ ha1 hK
  have hw : Γ ⊢[PRAAx] lower (splitWeight gd gk i y) (a*(one*one)) ((b*H)*(a*K)) :=
    product_lower _ _ a (b*H) (one*one) (a*K) hbH haK hρ hJκ
  have hE := lower_exp_prefix (argument gk i y) d ha
  have hbig : Γ ⊢[PRAAx] le one ((b*H)*(a*K)) := Common.one_le_mul _ _ hbH haK
  have hwE := product_lower _ _ _ _ one one hbig (le_refl one) hw hE
  have hone : Γ ⊢[PRAAx] lower (radiusPoint one one : PTm n) one one :=
    lower_radius one one one one (le_refl one) (le_refl one) (le_refl _)
  have hph := product_lower _ _ one one _ _ (le_refl one) (Common.one_le_mul _ _ hbig (le_refl one)) hone hwE
  have se := shifted_entry (Γ := Γ) (splitWeightBody gd gk) (argumentBody gk) i (succ d) y
  rw [split_weight_body_at, argument_body_at] at se
  have eq : Γ ⊢[PRAAx] inst2 (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) i (pairT (succ d) y) ≐
      qmul (radiusPoint one one) (qmul (splitWeight gd gk i y) (sum scalarBody (succ d) (argument gk i y))) := by
    have p := phase_at (Γ := Γ) unitPhase (splitWeightBody gd gk) (argumentBody gk) i (succ d) y
    rw [unit_phase_at] at p
    exact p.eqTrans (qmul_congr (.eqRefl _) se)
  have pos : Γ ⊢[PRAAx] positive (qmul (radiusPoint one one) (qmul (splitWeight gd gk i y)
      (sum scalarBody (succ d) (argument gk i y)))) :=
    positive_multiply _ _ (actual_positive_fraction one one (le_refl one))
      (positive_multiply _ _ (split_positive_row gd gk i y hs hn) (positive_prefix _ _ ha))
  refine .andI (positive_congr eq.eqSymm pos) ?_
  exact lower_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (lower_mono _ _ _ one (b*H*K) (Common.one_le_mul _ _ (le_refl one) (Common.one_le_mul _ _ hbig (le_refl one)))
      (Common.one_le_mul _ _ hbH hK) hph (by ipra_le 0))

/-! ### The window -/

/-- **The mass of the split quadrature on the window `M`**: `S_M ≥ M/(b H K)`. -/
theorem split_mass (gd gk : Grid) (M d y H K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady gd y) (hn : Γ ⊢[PRAAx] nearRows gd M y)
    (low : Γ ⊢[PRAAx] lowRoom gd H K y) (high : Γ ⊢[PRAAx] highRoom gd M H y)
    (kfloor : Γ ⊢[PRAAx] kernelFloor gk M y K) (ha : Γ ⊢[PRAAx] positiveTerms (argumentBody gk) M y) :
    Γ ⊢[PRAAx] lower (sum (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) M (pairT (succ d) y)) M
      (nodeDen gd y*H*K) := by
  have node : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (positive (inst2 (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) (var 0)
          (pairT (succ (Syn.shift d)) (Syn.shift y))) ⋏
        lower (inst2 (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) (var 0)
          (pairT (succ (Syn.shift d)) (Syn.shift y))) one (nodeDen gd (Syn.shift y)*Syn.shift H*Syn.shift K))) := by
    ipra_enter [hi] with [hs, low, high, kfloor, ha]
      using [subst_sourceReady, subst_lowRoom, subst_highRoom, subst_lowerTerms, subst_positiveTerms]
    have near := hn.allOpen.wk.impE hi
    have hk := lower_term _ _ _ _ _ (var 0) kfloor hi
    rw [kernel_body_at] at hk
    have harg := GaussianPositiveRealArithmetic.positive_term _ _ _ (var 0) ha hi
    rw [argument_body_at] at harg
    exact node_floor gd gk (var 0) (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift H) (Syn.shift K) hi hs near
      low high hk harg
  have hpos : Γ ⊢[PRAAx] positiveTerms (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) M
      (pairT (succ d) y) := by
    unfold positiveTerms
    refine .allI (.impI ?_)
    have h := node.allOpen.wk.impE Prf.hyp0
    simpa only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ] using h.andE₁
  have hlow : Γ ⊢[PRAAx] lowerTerms (phaseBody unitPhase (splitWeightBody gd gk) (argumentBody gk)) M
      (pairT (succ d) y) one (nodeDen gd y*H*K) := by
    unfold lowerTerms
    refine .allI (.impI ?_)
    have h := node.allOpen.wk.impE Prf.hyp0
    simpa [Syn.shift, subst_pairT, nodeDen, subst_scalarAt] using h.andE₂
  have hB : Γ ⊢[PRAAx] le one (nodeDen gd y*H*K) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (unit_positive _) low.andE₁) low.andE₂.andE₁
  exact lower_congr (.eqRefl _) (Common.mul_one_right M) (.eqRefl _)
    (lower_sum _ _ M (pairT (succ d) y) one (nodeDen gd y*H*K) hB hpos hlow)

#print axioms node_floor
#print axioms split_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoMass
