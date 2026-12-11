import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPaidAmplitude

/-! The two original right-edge grids have a uniform norm cap on the
computed common mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledGridCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalMetric (bounded subst_bounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData subst_nativeData)
open TwistThetaCommonChartMesh (rightMesh subst_rightMesh right_mesh_paid halfColumnCut)
open TwistThetaCommonChartSchedule (right_even_column_cut)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistThetaRightColumnCap (column_bound)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightGridCap (grid_bound)
open TwistThetaRightGridFactor (subst_fineStart)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPaidAmplitude (raw_amplitude_caps)
open TwistThetaRightPhase (gridPhase gridData subst_gridData)
open TwistThetaRightTimeKernel (quadrature subst_kernelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The even mesh gives the native inverse-square cap at each coefficient. -/
theorem grid_columns (H C E T K D N j p z r w B : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hH : Γ ⊢[PRAAx] le (E*fineStart C (rightMesh T K D N)) H) :
    let V := E*fineStart C (rightMesh T K D N)
    let y := gridData r w B V
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
      bounded (quadrature gridPhase (Syn.shift H) (var 0) (Syn.shift V) (Syn.shift j)
        (Syn.shift p) (Syn.shift z) (Syn.shift y)) (num 7) (num 4*(succ (var 0)*succ (var 0)))) := by
  intro V y
  have hW := (right_mesh_paid T K D N hT hK hN).andE₂
  have factPositive := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE, hW, factPositive] using [V, fineStart]
  ipra_enter [hk] with [hE, hT, hK, hN, hB, hj, hw, hH, hV]
    using [V, y, subst_fineStart, subst_rightMesh, subst_gridData, subst_re]
  ipra_scope k sh Δ
  let v := sh E*fineStart (sh C) (rightMesh (sh T) (sh K) (sh D) (sh N))
  let L := halfColumnCut (sh C) (sh E) (sh T) (sh K) (sh D) (sh N) k
  ipra_rcases (right_even_column_cut (sh C) (sh E) (sh T) (sh K) (sh D) (sh N) k
    hk hE hT hK hN) as ⟨hL, align, _⟩
  have read : Δ ⊢[PRAAx] v ≐ succ k*(L+L) :=
    align.eqSymm.eqTrans (by dsimp only [L]; ipra_ring)
  have cut : Δ ⊢[PRAAx] le (L+L) (sh H) := by
    have inMesh : Δ ⊢[PRAAx] le (L+L) v := by ipra_le! with [read]
    exact le_trans inMesh hH
  let M := monus (sh H) (L+L)
  have split : Δ ⊢[PRAAx] sh H ≐ (L+L)+M := eq_add_of_le cut
  change Δ ⊢[PRAAx] bounded (quadrature gridPhase (sh H) k v (sh j) (sh p) (sh z)
    (gridData (sh r) (sh w) (sh B) v)) (num 7) (num 4*(succ k*succ k))
  ipra_rw [split] using [quadrature, subst_kernelData, subst_sum]
  exact column_bound L M k v (sh j) (sh p) (sh z) (sh r) (sh w) (sh B) hL hV hB hj hw read

theorem scheduled_grid_caps (Q o c s H C E T K D N d p z r w B : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (paid : Γ ⊢[PRAAx] le (num 7) (unit (succ s)))
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hH : Γ ⊢[PRAAx] le (E*fineStart C (rightMesh T K D N)) H) :
    let V := E*fineStart C (rightMesh T K D N)
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r w B V
    Γ ⊢[PRAAx]
      bounded (originGrid rawCharacterBody gridPhase H C d V j p x z y) (num 4) one ⋏
      bounded (originGrid rawMobiusCharacterBody gridPhase H C d V j p x z y) (num 4) one := by
  intro V j x y
  have cols := grid_columns H C E T K D N j p z r w B hE hT hK hN hB (theta_parity_le_one Q o) hw hH
  have amps := raw_amplitude_caps Q o c s C hQ ho late paid
  ipra_split
  · apply grid_bound rawCharacterBody H C d V j p x z y hC _ cols
    ipra_enter [hi] with [amps] using [x, subst_nativeData, subst_inst2, subst_bounded]
    ipra_scope k _ _
    ipra_specialize amps at k as both with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
    exact both.andE₁
  · apply grid_bound rawMobiusCharacterBody H C d V j p x z y hC _ cols
    ipra_enter [hi] with [amps] using [x, subst_nativeData, subst_inst2, subst_bounded]
    ipra_scope k _ _
    ipra_specialize amps at k as both with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
    exact both.andE₂

#print axioms scheduled_grid_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledGridCap
