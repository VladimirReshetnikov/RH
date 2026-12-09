import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinNoGo
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinPole

/-!
# The normalised stage-zero mass of the joined grid is bounded independently of the anchor

Notation of `JoinNoGoCap` and `NormalisedJoinPole`: the joined grid `G₀ = joinGrid g s₀ c T P`
with dyadic denominator `b = 2^v` (`v` its grid clock), the anchor exponent `r`
(`joinAnchor g s₀ c T P`), the anchored kernel grid `joinStage` with denominator `2^(v+r)`, the
first demand `p₀` and the window of the stage zero

  `N₀ = 2^D · 2^(v+r)`,   `D = doublings(joinStage, floorAt(c, 0, p₀))` (`stageDoublings`).

The anchor room puts the first node in `[2^(v+r), 2 · 2^(v+r)]`, so every node of the window is
below `2^(r+D+1) b`: the log range is `L = r + D + 1` (`logRange`). With the density cap of
`DensityUpperCap` and a kernel cap `|κ_i| ≤ K` the normalised weights `w̃_i = w_i 2^(-ν)`
(`normJoinWeight ν`) satisfy `|w̃_i| ≤ (2 + L + c₊) K/(b 2^ν)` (`c₊` the stored positive centre of
the stage family at the stage zero), and the `N₀ = 2^(r+D) b` nodes give

  `|S̃| = |∑_(i<N₀) w̃_i| ≤ 2^(r+D) (2 + L + c₊) K / 2^ν ≤ 1`

as soon as `ν ≥ r + D + binaryLength((2 + L + c₊) K)` (`normExponent`). The bound `1` does not
depend on `r`; the normalisation is `ν = r + O(D + log(r + D + c₊ + K))`.

Proved here, as object derivations for free terms:

* `range_arith`, `exponent_arith`, `mass_arith`: the arithmetic (free variables);
* `join_window_eq`: `N₀ = 2^D · 2^(v+r)`;
* `join_node_range`: the node range `b + o + N₀ ≤ 2^L b` of the density grid at the stage zero;
* `norm_mass_upper`: **the normalised stage-zero mass is at most `1`**: from the source hypotheses
  (i) of `NormalisedJoinTop.normalised_join_contradiction` (verbatim: `srcF`, `srcG`,
  `unitAtNodes`, `scalar`, `hv`), the kernel cap on the window `N₀` and `ν ≥ normExponent`;
* `massNorm`, `mass_norm_at`, `norm_mass_upper_at`: the same for the explicit program
  `ν = massNorm g s₀ c T P K` (the kernel cap `K` a program of the datum), with `ν(x) = normExponent`;
* `norm_room_fails`: for every `ν ≥ normExponent` (in particular `massNorm`) the room of the
  stage-zero no-go is refutable (`NormalisedJoinNoGo.norm_room_false`), so the normalised
  stage-zero mass lower bound is consistent with every cap: the no-go does not go through.

Not proved here (explicit hypotheses of `norm_mass_upper`): the kernel cap `kcap`
(`|κ_i| ≤ K` on the window `N₀` of the anchored stage zero; see `DensityUpperMass`) and the
choice `hν` of the normalisation (discharged for `massNorm`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperJoin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleWindow (doublings floorAt window_at)
open ActualScheduleFamily (stageGrid at_stage source_ready_stage)
open BlockCoverStage (node_den_stage)
open AnchoredChainGrid (anchorGrid anchor_den_at)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (saturatedGrid firstDemand)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinStage joinWindowProgram joinWindow)
open NormalisedJoinPole (normJoinWeight)
open NormalisedJoinNoGo (norm_room_false)
open DensityUpperCap (bounded_rescale)
open DensityUpperMass (kernelCap nodeRange norm_mass_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Arithmetic (free variables) -/

/-- `b + (o + Pd E) ≤ 2 Pd E` from `o + b ≤ 2E` and `2 ≤ Pd`. -/
theorem range_arith (b o E Pd : PTm n) (hroom : Γ ⊢[PRAAx] le (o+b) (two*E)) (hPd : Γ ⊢[PRAAx] le two Pd) :
    Γ ⊢[PRAAx] le (b+(o+Pd*E)) (two*Pd*E) := by
  ipra_le sl hroom+𝔞 E*sl hPd

/-- `2^(R+D+1) 2^v = 2 · 2^D · 2^(v+R)`. -/
theorem exponent_arith (v R D : PTm n) :
    Γ ⊢[PRAAx] two*pw two D*pw two (v+R) ≐ pw two (succ (R+D))*pw two v := by
  ipra_rw! [pw_add two v R, pw_succ two (R+D), pw_add two R D]

/-- `N₀ (CK) ≤ b 2^V` from `N₀ = 2^D 2^(v+R)`, `b = 2^v`, `CK ≤ 2^Λ` and `R + D + Λ ≤ V`. -/
theorem mass_arith (N₀ b CK v R D Λ V : PTm n) (eN : Γ ⊢[PRAAx] N₀ ≐ pw two D*pw two (v+R))
    (eb : Γ ⊢[PRAAx] b ≐ pw two v) (hΛ : Γ ⊢[PRAAx] le CK (pw two Λ)) (hV : Γ ⊢[PRAAx] le (R+D+Λ) V) :
    Γ ⊢[PRAAx] le ((N₀*(CK*one))*one) (one*(b*pw two V)) := by
  have e : Γ ⊢[PRAAx] N₀*pw two Λ ≐ pw two v*pw two (R+D+Λ) := by
    ipra_rw! [eN, pw_add two v R, pw_add two (R+D) Λ, pw_add two R D]
  ipra_rw [eb]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (le_trans (le_congr (.eqRefl _) e (mul_le_mul_left N₀ hΛ))
      (mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two hV)))

/-! ### The window of the stage zero -/

/-- The window `N₀` of the anchored stage zero. -/
abbrev stageWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x

/-- The doublings `D` of the window of the stage zero. -/
abbrev stageDoublings (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  doublings (joinStage g s₀ c T P) (floorAt (constantCap c) zero (firstDemand g c T P x) x) x

/-- The log range `L = r + D + 1` of the window of the stage zero. -/
abbrev logRange (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  succ (scalarAt (joinAnchor g s₀ c T P) x+stageDoublings g s₀ c T P x)

/-- The weight constant `(2 + L + c₊) K` of the stage zero. -/
abbrev massConstant (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x K : PTm n) : PTm n :=
  (two+logRange g s₀ c T P x+scalarAt (stageGrid (joinGrid g s₀ c T P)).centerPos (pairT zero x))*K

/-- **The normalisation exponent** `r + D + binaryLength((2 + L + c₊) K)`. -/
abbrev normExponent (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x K : PTm n) : PTm n :=
  scalarAt (joinAnchor g s₀ c T P) x+stageDoublings g s₀ c T P x+binaryLength (massConstant g s₀ c T P x K)

/-- `N₀ = 2^D · 2^(v+r)`. -/
theorem join_window_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] stageWindow g s₀ c T P x ≐
      pw two (stageDoublings g s₀ c T P x)*
        pw two (scalarAt (joinGrid g s₀ c T P).gridClock x+scalarAt (joinAnchor g s₀ c T P) x) := by
  dsimp only [stageWindow, joinWindowProgram]
  rw [window_at]
  refine congrMul (.eqRefl _) ?_
  simpa only [anchor_den_at] using
    node_den_stage (Γ := Γ) (anchorGrid (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)) zero x

/-- **The node range of the stage zero**: `b + o + N₀ ≤ 2^(r+D+1) b`. -/
theorem join_node_range (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] nodeRange (stageGrid (joinGrid g s₀ c T P)) (stageWindow g s₀ c T P x)
      (logRange g s₀ c T P x) (pairT zero x) := by
  unfold nodeRange; dsimp only [logRange]
  ipra_rw [node_den_stage (joinGrid g s₀ c T P) zero x,
    at_stage (joinGrid g s₀ c T P).offset zero x, join_window_eq g s₀ c T P x,
    ← exponent_arith (scalarAt (joinGrid g s₀ c T P).gridClock x)
      (scalarAt (joinAnchor g s₀ c T P) x) (stageDoublings g s₀ c T P x)] using [stageGrid]
  exact range_arith _ _ _ _
    (OneBlockJoinClock.clock_anchor_room (saturatedGrid g T) s₀ (joinBound g c T P) x).andE₂
    (le_base_pw (le_trans Common.one_le_two (le_add_right _ _)))

/-! ### The mass -/

/-- **The normalised stage-zero mass is at most `1`.** The source hypotheses (i) of
`normalised_join_contradiction`, the kernel cap `|κ_i| ≤ K` on the window `N₀` of the anchored
stage zero and `ν(x) ≥ r + D + binaryLength((2 + L + c₊) K)` give
`|∑_(i<N₀) w̃_i| ≤ 1` for the normalised weights `w̃_i = w_i 2^(-ν)`. -/
theorem norm_mass_upper (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (kcap : Γ ⊢[PRAAx] kernelCap (joinStage g s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x) K)
    (hν : Γ ⊢[PRAAx] le (normExponent g s₀ c T P x K) (scalarAt ν x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight ν g s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x)) one one := by
  let G₀ := joinGrid g s₀ c T P
  exact bounded_rescale _ _ _ one one
    (Common.one_le_mul _ _ (GaussianCoefficientNameBounds.unit_positive _) (pw_one_le Common.one_le_two _))
    (le_refl one)
    (norm_mass_cap ν (stageGrid G₀) (joinStage g s₀ c T P) (stageWindow g s₀ c T P x)
      (logRange g s₀ c T P x) (pairT zero x) K
      (source_ready_stage G₀ zero x
        (one_block_inputs (saturatedGrid g T) (joinInputs g s₀ c T P) (joinBound g c T P) M x
          srcF srcG unitAtNodes scalar hv).andE₁)
      (join_node_range g s₀ c T P x) kcap)
    (mass_arith _ _ _ (scalarAt G₀.gridClock x) (scalarAt (joinAnchor g s₀ c T P) x) (stageDoublings g s₀ c T P x)
      _ _ (join_window_eq g s₀ c T P x) (node_den_stage G₀ zero x)
      (binary_length_correct (massConstant g s₀ c T P x K)).andE₁
      (le_congr (.eqRefl _) (Prf.eqCongr ν fun _ => (snd_pair _ _).eqSymm) hν))

/-! ### The explicit normalisation -/

/-- **The normalisation program** `ν = r + D + binaryLength((2 + L + c₊) K)` for a kernel-cap
program `K`. -/
def massNorm (g : Grid) (s₀ : Inputs) (c T P K : PTm 1) : PTm 1 := normExponent g s₀ c T P (var 0) K

theorem mass_norm_at (g : Grid) (s₀ : Inputs) (c T P K : PTm 1) (x : PTm n) :
    scalarAt (massNorm g s₀ c T P K) x = normExponent g s₀ c T P x (scalarAt K x) := by
  simp [massNorm, scalarAt, Syn.subst_subst, subst_binaryLength, ActualScheduleWindow.subst_doublings,
    ActualScheduleWindow.subst_floorAt]
  rfl

/-- `norm_mass_upper` for the explicit normalisation `massNorm`: no hypothesis on `ν`. -/
theorem norm_mass_upper_at (g : Grid) (s₀ : Inputs) (M c T P K : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (kcap : Γ ⊢[PRAAx] kernelCap (joinStage g s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x) (scalarAt K x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight (massNorm g s₀ c T P K) g s₀ c T P) (stageWindow g s₀ c T P x)
      (pairT zero x)) one one :=
  norm_mass_upper (massNorm g s₀ c T P K) g s₀ M c T P x (scalarAt K x) srcF srcG unitAtNodes scalar hv kcap
    (by rw [mass_norm_at]; exact le_refl _)

/-! ### Sanity: the stage-zero no-go does not apply -/

/-- **For every `ν ≥ normExponent` the room of the stage-zero no-go is refutable**
(`norm_room_false` with `r ≤ ν`): `(2(B+1)+1) · 2^h · K' · 2^ν ≤ 2 · 2^r` is contradictory for every
cap `B`, every `h` and every `K' ≥ 1`. -/
theorem norm_room_fails (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x K B h K' : PTm n) (φ : Fm PTm n)
    (hν : Γ ⊢[PRAAx] le (normExponent g s₀ c T P x K) (scalarAt ν x)) (hK' : Γ ⊢[PRAAx] le one K')
    (room : Γ ⊢[PRAAx] le (succ (two*(B+one))*(pw two h*K'*pw two (scalarAt ν x)))
      (two*pw two (scalarAt (joinAnchor g s₀ c T P) x))) :
    Γ ⊢[PRAAx] φ :=
  norm_room_false B h K' (scalarAt (joinAnchor g s₀ c T P) x) (scalarAt ν x) φ hK'
    (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) hν) room

#print axioms range_arith
#print axioms exponent_arith
#print axioms mass_arith
#print axioms join_window_eq
#print axioms join_node_range
#print axioms norm_mass_upper
#print axioms norm_mass_upper_at
#print axioms norm_room_fails

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperJoin
