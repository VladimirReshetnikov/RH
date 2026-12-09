import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoCap

/-!
# The arithmetic condition of the stage-zero no-go, from the definitions of the joined grid

`JoinNoGoCap.join_cap_false` needs `room : (2(c+1)+1) · 2^h · 2^k ≤ 2 · 2^r` (`c = c(x)` the cap,
`r` the anchor exponent, `h = ⌊r/2⌋ + 3`, `2^(-k)` the kernel floor). On the joined grid
`r = e M - 1` with `e ≥ 62501` and the block number `M = D + L + 1`, `D = 2 + ⌊2 F v/u⌋` the doubling
budget of the demand bound `F = joinBound g c T P`, and `F = 32 τ + p₀ ≥ binaryLength(4(c+1))`
(`τ = stepTail(c, p₀ + 2)` the tail of the stage zero). So `r/2` exceeds `31250 (2F v/u + 3)`, while
the condition needs only `r/2 ≥ k + binaryLength(4(c+1)) + 2`.

Results (arbitrary terms, arbitrary context):

* `room_of_exponent`: `room` from `2c + 3 ≤ 2^L` and `L + k + 2 ≤ ⌊r/2⌋`;
* `half_large`: the arithmetic `L + k + 2 ≤ ⌊R/2⌋` from `R + 1 = e M`, `e ≥ 62501`,
  `M ≥ 3 + 2F`, `L ≤ F`, `k + 3 ≤ F`;
* `join_room`: `room` on the joined grid for `K = 2^k`, from `1 ≤ u ≤ v` and `k + 3 ≤ F(x)`;
* `join_no_go`: **the no-go**: the hypotheses of `join_cap_false` without `room`, with the kernel
  floor `κ_i ≥ 2^(-k)`, `1 ≤ u ≤ v` and `k + 3 ≤ F(x)`, derive every formula.

The natural kernel floor on the window of the mass estimate is `k = 2 T u + 1`: the target of the
kernel `(2^r b / a_i)^(T u)` is at least `4^(-T u)` for `a_i ≤ 4 · 2^r b`. The condition
`k + 3 ≤ F(x)` then reads `2 T u + 4 ≤ F(x)`; the demand bound `F(x)` is at least the demand of the
stage zero, at least `10^T` times the final demand.

Not proved here: the kernel floor (`kfloor`) and the conditions `u ≤ v`, `k + 3 ≤ F(x)` are explicit
hypotheses of `join_no_go`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoRoom

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open ActualScheduleClock (degreeProgram)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap capAt constant_cap_at)
open ContinuationAssembly (saturatedGrid contSlack firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinStage joinWindowProgram joinWeight joinArgument
  joinWindow)
open JoinNoGoMass (kernelFloor)
open JoinNoGoCap (massWindow massExponent join_cap_false)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Arithmetic (free variables) -/

/-- `room` from `2B + 3 ≤ 2^L` and `L + k + 2 ≤ ⌊R/2⌋`. -/
theorem room_of_exponent (B R L k : PTm n) (hL : Γ ⊢[PRAAx] le (succ (two*(B+one))) (pw two L))
    (h : Γ ⊢[PRAAx] le (L+k+num 2) (quo R two)) :
    Γ ⊢[PRAAx] le (succ (two*(B+one))*(pw two (quo R two+num 3)*pw two k)) (two*pw two R) := by
  have h2 : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one := .eqRefl _
  have hq2 : Γ ⊢[PRAAx] le (two*quo R two) R := Division.mul_quo_le h2
  have hexp : Γ ⊢[PRAAx] le (L+(quo R two+num 3)+k) (succ R) := by ipra_le sl h+sl hq2
  have eq : Γ ⊢[PRAAx] pw two L*(pw two (quo R two+num 3)*pw two k) ≐ pw two (L+(quo R two+num 3)+k) :=
    ((by ipra_ring : Γ ⊢[PRAAx] pw two L*(pw two (quo R two+num 3)*pw two k) ≐
        (pw two L*pw two (quo R two+num 3))*pw two k).eqTrans
      (congrMul (pw_add two L _).eqSymm (.eqRefl _))).eqTrans (pw_add two _ k).eqSymm
  have top : Γ ⊢[PRAAx] pw two (succ R) ≐ two*pw two R := (pw_succ two R).eqTrans (mul_comm _ _)
  exact le_trans (mul_le_mul_right _ hL)
    (le_congr eq.eqSymm top (pw_le_pw_exp Common.one_le_two hexp))

/-- **The half anchor is large**: `L + k + 2 ≤ q` from `R ≤ 2q + 1`, `R + 1 = e M`, `e ≥ 62501`,
`M ≥ 3 + 2F`, `L ≤ F`, `k + 3 ≤ F`. -/
theorem half_large (R q e M F L k : PTm n) (hq : Γ ⊢[PRAAx] le R (succ (two*q))) (hR : Γ ⊢[PRAAx] succ R ≐ e*M)
    (he : Γ ⊢[PRAAx] le (num 62501) e) (hM : Γ ⊢[PRAAx] le (num 3+two*F) M)
    (hLF : Γ ⊢[PRAAx] le L F) (hk : Γ ⊢[PRAAx] le (k+num 3) F) :
    Γ ⊢[PRAAx] le (L+k+num 2) q :=
  Common.mul_cancel_le Common.one_le_two
    (by ipra_le sl hq+sl he*𝔞 M+62501*sl hM+2*sl hLF+2*sl hk+124998*𝔞 F+187503 with natEq hR :
      Γ ⊢[PRAAx] le (two*(L+k+num 2)) (two*q))

/-! ### The joined grid -/

/-- **`room` on the joined grid** for the kernel floor `2^(-k)`, from `1 ≤ u ≤ v` and `k + 3 ≤ F(x)`. -/
theorem join_room (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x k : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (huv : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x))
    (hk : Γ ⊢[PRAAx] le (k+num 3) (scalarAt (joinBound g c T P) x)) :
    Γ ⊢[PRAAx] le (succ (two*(capAt c x+one))*(pw two (massExponent g s₀ c T P x)*pw two k))
      (two*pw two (scalarAt (joinAnchor g s₀ c T P) x)) := by
  let Fp := joinBound g c T P
  let F := scalarAt Fp x
  let g₁ := OneBlockChoice.orderGrid (saturatedGrid g T) Fp
  let L₁ := OneBlockChoice.oneFloor (saturatedGrid g T) (joinInputs g s₀ c T P) Fp
  let e := scalarAt (BlockGridChoice.scaleExponent g₁) x
  let M := scalarAt (BlockGridChoice.blockNumber g₁ Fp L₁) x
  let R := scalarAt (joinAnchor g s₀ c T P) x
  let B := capAt c x
  let L := binaryLength (two*(two*(B+one)))
  let fd := firstDemand g c T P x
  -- `2B + 3 ≤ 2^L`
  have hL : Γ ⊢[PRAAx] le (succ (two*(B+one))) (pw two L) :=
    le_trans (by ipra_le 2*𝔞 B+1) (binary_length_correct _).andE₁
  -- `L ≤ F`: the demand bound is `32 τ + p₀` with `τ ≥ L`
  have hτ : Γ ⊢[PRAAx] le L (ActualScheduleClock.tail (constantCap c) (pred zero) fd x) := by
    show Γ ⊢[PRAAx] le L (ActualLaplaceStep.stepTail (inst2 (constantCap c) (pred zero) x) (fd+two))
    rw [constant_cap_at]
    exact le_trans (le_add_left L _) (le_add_right _ one)
  have eF : F = num 32*ActualScheduleClock.tail (constantCap c) (pred zero) fd x+fd := by
    show scalarAt (BlockNodesGuard.demandProgram (constantCap c) (contSlack g c) T P) x = _
    rw [BlockNodesGuard.demand_at]
    rfl
  have hLF : Γ ⊢[PRAAx] le L F := by
    rw [eF]
    exact le_trans hτ (by ipra_le 31*𝔞 (ActualScheduleClock.tail (constantCap c) (pred zero) fd x)+𝔞 fd)
  -- the block number `M ≥ 3 + 2F`
  have hupos : Γ ⊢[PRAAx] succ (pred (scalarAt g.shiftNumerator x)) ≐ scalarAt g.shiftNumerator x :=
    ActualScheduleWindow.succ_pred hu
  have hquo : Γ ⊢[PRAAx] le (two*F) (quo (two*F*scalarAt g.shiftDenominator x)
      (succ (pred (scalarAt g.shiftNumerator x)))) :=
    Division.le_quo_of_mul_le (.eqRefl _)
      (le_congr (congrMul hupos.eqSymm (.eqRefl _)) (.eqRefl _)
        (by ipra_le 2*𝔞 F*sl huv : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x*(two*F))
          (two*F*scalarAt g.shiftDenominator x)))
  have hM : Γ ⊢[PRAAx] le (num 3+two*F) M := by
    show Γ ⊢[PRAAx] le (num 3+two*F) (scalarAt (BlockGridChoice.blockNumber g₁ Fp L₁) x)
    rw [BlockGridChoice.block_number_at]
    show Γ ⊢[PRAAx] le (num 3+two*F) (succ (two+quo (two*F*scalarAt g.shiftDenominator x)
      (succ (pred (scalarAt g.shiftNumerator x)))+scalarAt L₁ x))
    ipra_le sl hquo+𝔞 (scalarAt L₁ x)
  -- the anchor `R = e M - 1`
  have he : Γ ⊢[PRAAx] le (num 62501) e := BlockGridChoice.exponent_large g₁ x
  have hRe : R = pred (e*M) := AnchoredChainFrozen.frozen_anchor_at g₁ Fp L₁ x
  have hM1 : Γ ⊢[PRAAx] le one M := by ipra_le sl hM+2+2*𝔞 F
  have he1 : Γ ⊢[PRAAx] le one e := by ipra_le sl he+62500
  have hX1 : Γ ⊢[PRAAx] le one (e*M) := Common.one_le_mul _ _ he1 hM1
  have hR : Γ ⊢[PRAAx] succ R ≐ e*M := by rw [hRe]; exact ActualScheduleWindow.succ_pred hX1
  have h2 : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one := .eqRefl _
  have hlt : Γ ⊢[PRAAx] le (succ R) (two*succ (quo R two)) := Division.lt_mul_succ_quo h2
  have hq : Γ ⊢[PRAAx] le R (succ (two*quo R two)) := by ipra_le sl hlt
  exact room_of_exponent B R L k hL (half_large R (quo R two) e M F L k hq hR he hM hLF hk)

/-- **The stage-zero no-go of the joined grid.** The hypotheses (i) of `one_block_contradiction`
with `hv`, the stage-zero germ data and `initial`, a kernel floor `κ_i ≥ 2^(-k)` on the first
`2 · 2^(c+r)` nodes of the anchored stage zero, `1 ≤ T(x)`, `1 ≤ u ≤ v` and `k + 3 ≤ F(x)` derive
every formula. -/
theorem join_no_go (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3) (x k : PTm n) (φ : Fm PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (hcan₀ : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G zero (firstDemand g c T P x) x)
      (inst3 degreeProgram zero (firstDemand g c T P x) x) (succ (inst3 degreeProgram zero (firstDemand g c T P x) x)))
    (cap₀ : Γ ⊢[PRAAx] diskCap (inst3 G zero (firstDemand g c T P x) x) (num 32) one (capAt c x) one)
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (joinWeight g s₀ c T P) (joinArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (kfloor : Γ ⊢[PRAAx] kernelFloor (joinStage g s₀ c T P) (massWindow g s₀ c T P x) (pairT zero x) (pw two k))
    (huv : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x))
    (hk : Γ ⊢[PRAAx] le (k+num 3) (scalarAt (joinBound g c T P) x)) :
    Γ ⊢[PRAAx] φ :=
  join_cap_false g s₀ M c T P G x (pw two k) φ srcF srcG unitAtNodes scalar hv hT hC₀ hcan₀ cap₀ initial
    (pw_one_le Common.one_le_two k) kfloor (join_room g s₀ c T P x k hu huv hk)

#print axioms room_of_exponent
#print axioms half_large
#print axioms join_room
#print axioms join_no_go

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoRoom
