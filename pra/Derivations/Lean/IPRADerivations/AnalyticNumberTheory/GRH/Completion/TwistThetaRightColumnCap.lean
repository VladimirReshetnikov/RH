import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightColumnWindow
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerPerturbation
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.PowerTactics

/-! A uniform inverse-square cap on each complete native right-edge column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalHornerPerturbation (bounded_sum_same_den)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TwistThetaAmplitudes (amplitude_at subst_unitAmplitudes)
open TwistThetaRightColumnTail (native_tail_bound tail)
open TwistThetaRightColumnWindow (head_bound head_cell_bound)
open TwistThetaRightPhase (gridPhase gridData subst_gridData grid_phase_units)
open TwistThetaRightTimeKernel (quadrature kernelBody kernelData subst_kernelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem second_half_bound (L k V j p z r w B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (tail gridPhase L L k V j p z (gridData r w B V))
      (L*(L+L)) (V*V) := by
  have phases := grid_phase_units r w B V (L+L) hB hV hw
  have hDen : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  ipra_qsum_bound [hi] with [hV, hDen, hj, phases]
    using [tail, subst_kernelData, subst_gridData, subst_unitAmplitudes]
  ipra_scope i sh Δ
  let a := sh L+i
  let v := sh V
  let y := gridData (sh r) (sh w) (sh B) v
  have before : Δ ⊢[PRAAx] lt a (sh L+sh L) := by
    ipra_le! with [hi] using [a, sh, Syn.shift]
  have step : Δ ⊢[PRAAx] le (succ a) (sh L+sh L) := by ipra_le! with [before]
  have phase := amplitude_at gridPhase (sh L+sh L) y a phases before
  have head := head_cell_bound a (sh k) v (sh j) (sh p) (sh z) y hV hj phase
  exact bounded_radius_mono_same hDen step head

/-- Split at time 1/(k+1) and bound the two equal parts of the head separately. -/
theorem column_bound (L M k V j p z r w B : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (align : Γ ⊢[PRAAx] V ≐ succ k*(L+L)) :
    Γ ⊢[PRAAx] bounded (quadrature gridPhase ((L+L)+M) k V j p z (gridData r w B V))
      (num 7) (num 4*(succ k*succ k)) := by
  let K := succ k
  let y := gridData r w B V
  let f := kernelBody gridPhase
  let x := kernelData k V j p z y
  let head₂ := tail gridPhase L L k V j p z y
  let end₁ := tail gridPhase (L+L) M k V j p z y
  let D := pw K (num 3)*(L+L)
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hEnd : Γ ⊢[PRAAx] le one (L+L) := by ipra_le! with [hL]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hEnd] using [D, K]
  have hSquare : Γ ⊢[PRAAx] le one (num 4*(K*K)) := by ipra_pos using [K]
  have splitHead : Γ ⊢[PRAAx] sum f (L+L) x ≐ qadd (sum f L x) head₂ := by
    ipra_qsum_split L L using [head₂, tail, f, x]
  have splitTail : Γ ⊢[PRAAx] sum f ((L+L)+M) x ≐ qadd (sum f (L+L) x) end₁ := by
    ipra_qsum_split (L+L) M using [end₁, tail, f, x]
  have initial := head_bound L k V j p z r w B hB hV hj hw
  have middle := second_half_bound L k V j p z r w B hV hB hj hw
  have tailCap := native_tail_bound gridPhase (L+L) M k V j p z y hEnd hV hj
    (grid_phase_units r w B V ((L+L)+M) hB hV hw)
  change Γ ⊢[PRAAx] V ≐ K*(L+L) at align
  have cube : Γ ⊢[PRAAx] pw K (num 3) ≐ K*K*K := by ipra_pow_eq
  have tailRadius : Γ ⊢[PRAAx] V*(V*V) ≐ (num 4*(L*L))*D := by
    dsimp only [D]
    ipra_rw [align, cube]
    ipra_ring
  have rest : Γ ⊢[PRAAx] bounded end₁ (num 4*(L*L)) (V*V) :=
    bounded_radius_mono _ _ _ _ _ hD hVV (le_congr tailRadius.eqSymm (.eqRefl _) (le_refl _)) tailCap
  have atHead : Γ ⊢[PRAAx] bounded (sum f (L+L) x) (L*L+L*(L+L)) (V*V) :=
    bound_congr splitHead.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_sum_same_den _ _ _ _ _ hVV initial middle)
  have total : Γ ⊢[PRAAx] bounded (sum f ((L+L)+M) x) (num 7*(L*L)) (V*V) :=
    bound_congr splitTail.eqSymm (by ipra_ring) (.eqRefl _)
      (bounded_sum_same_den _ _ _ _ _ hVV atHead rest)
  have radius : Γ ⊢[PRAAx] (num 7*(L*L))*(num 4*(K*K)) ≐ num 7*(V*V) := by
    ipra_rw [align]
    ipra_ring
  exact bounded_radius_mono _ _ _ _ _ hVV hSquare (le_congr radius.eqSymm (.eqRefl _) (le_refl _)) total

#print axioms column_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnCap
