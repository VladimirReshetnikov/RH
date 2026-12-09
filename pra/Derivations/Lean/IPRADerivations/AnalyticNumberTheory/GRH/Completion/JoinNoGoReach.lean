import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoin

/-!
# How far left the joined continuation reaches

Notation of `OneBlockJoin`: the grid `g` has the shift `u/v` and the kernel denominator `w`; the
joined grid keeps them and has the kernel numerator `j₀ = T u w` (`saturatedGrid g T`, the program
`T` read at `x`); the anchored stage family `joinStage` has, at the stage `t`, the kernel exponent
`σ_t = J_t / W` with

  `J_t = j₀ · 2v ∸ t · u w`,   `W = w · 2v`        (`ActualScheduleFamily.stageGrid`),

so `σ_0 = T u` and `σ_t = u (T - t/(2v))`. In the normalized coordinate `z` of the pilot the
quadrature of the stage `t` is `∑_i w_i (n_i / 2^r b)^(-σ_t + (u/v) z)`, and the pole test of
`one_block_contradiction` (`witness`) evaluates the stage `T` at displacement one
(`E_(d+1)(α_i) ≈ e^(α_i)`, `α_i ≈ (u/v) log(n_i/2^r b)`), i.e. at the abscissa

  `σ_T - u/v = u (T (2v - 1) - 2) / (2v)`.

Proved here, for arbitrary terms:

* `join_kernel_numerator`, `join_kernel_denominator`: `J_t` and `W` of `joinStage` at `(t,x)`
  in terms of `T(x)`, `u(x)`, `v(x)`, `w(x)`;
* `join_initial_exponent`: `J_0 = T u · W`, i.e. `σ_0 = T u`;
* `join_final_exponent`: `J_T + T u w = T u w · 2v` and `T u · W ≤ 2 J_T` (`σ_T ≥ T u / 2`) for
  `v ≥ 1`;
* `join_witness_right`: if `T u (2v - 1) ≥ 2(u + v)` then `σ_T - u/v ≥ 1`
  (`W v + u W ≤ J_T v`): the witness point of the last stage lies right of the critical strip;
* `join_witness_left`: if `T u (2v - 1) < 2(u + v)` then `σ_T - u/v < 1`.

So the last witness point reaches `Re s < 1` exactly when `T u (2v - 1) < 2 (u + v)`: for `v = 1`
when `T ≤ 2`, or `T = 3` and `u = 1` (the abscissa `u(T - 2)/2`); for `v ≥ 2` only when
`T u ≤ 2` up to finitely many `u`. The starting abscissa `σ_0 = T u` grows with the number of
stages, and the travel `T u /(2v)` is at most half of it.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoReach

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleFamily (kernel_numerator_at kernel_denominator_at)
open AnchoredChainGrid (anchorGrid)
open OneBlockJoin (joinGrid joinAnchor joinStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- **The kernel numerator of the stage `t`**: `J_t = (T u w) · 2v ∸ t · u w`. -/
theorem join_kernel_numerator (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT t x) ≐
      monus ((scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))*
          (two*scalarAt g.shiftDenominator x))
        (t*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x)) := by
  have h := kernel_numerator_at (Γ := Γ) (anchorGrid (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)) t x
  have e : scalarAt (anchorGrid (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)).kernelNumerator x =
      scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x) := by
    show scalarAt (T*(g.shiftNumerator*g.kernelDenominator)) x = _
    simp only [scalarAt, PTm.subst_mul]
  rw [e] at h
  exact h

/-- **The kernel denominator of every stage**: `W = w · 2v`. -/
theorem join_kernel_denominator (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT t x) ≐
      scalarAt g.kernelDenominator x*(two*scalarAt g.shiftDenominator x) :=
  kernel_denominator_at (anchorGrid (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)) t x

/-- **The stage zero**: `J_0 = T u · W`, the kernel exponent `σ_0 = T u`. -/
theorem join_initial_exponent (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT zero x) ≐
      (scalarAt T x*scalarAt g.shiftNumerator x)*(scalarAt g.kernelDenominator x*(two*scalarAt g.shiftDenominator x)) :=
  (join_kernel_numerator g s₀ c T P zero x).eqTrans
    ((congrMonus (.eqRefl _) (zero_mul _)).eqTrans ((monus_zero _).eqTrans (by ipra_ring)))

/-! ### Arithmetic of the exponents (free variables) -/

theorem final_arith (J Tx u w v : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (hJ : Γ ⊢[PRAAx] J ≐ monus ((Tx*(u*w))*(two*v)) (Tx*(u*w))) :
    Γ ⊢[PRAAx] (J+Tx*(u*w) ≐ (Tx*(u*w))*(two*v)) ⋏ le ((Tx*u)*(w*(two*v))) (two*J) := by
  have hA : Γ ⊢[PRAAx] le (Tx*(u*w)) ((Tx*(u*w))*(two*v)) := by ipra_le 𝔞 Tx*𝔞 u*𝔞 w*(2*sl hv+1)
  have e : Γ ⊢[PRAAx] J+Tx*(u*w) ≐ (Tx*(u*w))*(two*v) :=
    (congrAdd hJ (.eqRefl _)).eqTrans ((add_comm _ _).eqTrans (eq_add_of_le hA).eqSymm)
  refine .andI e ?_
  ipra_le 𝔞 Tx*𝔞 u*𝔞 w*2*sl hv with 2*natEq e

theorem right_arith (J W Tx u w v : PTm n)
    (e : Γ ⊢[PRAAx] J+Tx*(u*w) ≐ (Tx*(u*w))*(two*v)) (eW : Γ ⊢[PRAAx] W ≐ w*(two*v))
    (hTu : Γ ⊢[PRAAx] le (two*v+two*u+Tx*u) (Tx*u*(two*v))) :
    Γ ⊢[PRAAx] le (W*v+u*W) (J*v) := by
  have goal : Γ ⊢[PRAAx] le ((w*(two*v))*v+u*(w*(two*v))) (J*v) := by
    ipra_le 𝔞 v*𝔞 w*sl hTu with 𝔞 v*natEq e
  exact le_congr (congrAdd (congrMul eW.eqSymm (.eqRefl v)) (congrMul (.eqRefl _) eW.eqSymm)) (.eqRefl _) goal

theorem left_arith (J W Tx u w v : PTm n) (hv : Γ ⊢[PRAAx] le one v) (hw : Γ ⊢[PRAAx] le one w)
    (e : Γ ⊢[PRAAx] J+Tx*(u*w) ≐ (Tx*(u*w))*(two*v)) (eW : Γ ⊢[PRAAx] W ≐ w*(two*v))
    (hTu : Γ ⊢[PRAAx] le (succ (Tx*u*(two*v))) (two*v+two*u+Tx*u)) :
    Γ ⊢[PRAAx] le (succ (J*v)) (W*v+u*W) := by
  have hvw : Γ ⊢[PRAAx] le one (v*w) := Common.one_le_mul _ _ hv hw
  have goal : Γ ⊢[PRAAx] le (succ (J*v)) ((w*(two*v))*v+u*(w*(two*v))) := by
    ipra_le 𝔞 v*𝔞 w*sl hTu+sl hvw with -𝔞 v*natEq e
  exact le_congr (.eqRefl _) (congrAdd (congrMul eW.eqSymm (.eqRefl v)) (congrMul (.eqRefl _) eW.eqSymm)) goal

/-! ### The last stage of the joined grid -/

/-- **The last stage**: `J_T + T u w = T u w · 2v`, and `T u · W ≤ 2 J_T` (`σ_T ≥ T u/2`). -/
theorem join_final_exponent (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] (scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)+
        scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x) ≐
        (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))*(two*scalarAt g.shiftDenominator x)) ⋏
      le ((scalarAt T x*scalarAt g.shiftNumerator x)*(scalarAt g.kernelDenominator x*(two*scalarAt g.shiftDenominator x)))
        (two*scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)) :=
  final_arith _ _ _ _ _ hv (join_kernel_numerator g s₀ c T P (scalarAt T x) x)

/-- **The witness of the last stage right of the critical strip**: if `T u (2v - 1) ≥ 2(u + v)`,
then `σ_T - u/v ≥ 1`, i.e. `W v + u W ≤ J_T v`. -/
theorem join_witness_right (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hTu : Γ ⊢[PRAAx] le (two*scalarAt g.shiftDenominator x+two*scalarAt g.shiftNumerator x+
        scalarAt T x*scalarAt g.shiftNumerator x)
      (scalarAt T x*scalarAt g.shiftNumerator x*(two*scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx] le (scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x+
        scalarAt g.shiftNumerator x*scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x))
      (scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x) :=
  right_arith _ _ _ _ _ _ (join_final_exponent g s₀ c T P x hv).andE₁
    (join_kernel_denominator g s₀ c T P (scalarAt T x) x) hTu

/-- **The witness of the last stage inside `Re s < 1`**: if `T u (2v - 1) < 2(u + v)`, then
`σ_T - u/v < 1`, i.e. `J_T v < W v + u W`. -/
theorem join_witness_left (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hTu : Γ ⊢[PRAAx] le (succ (scalarAt T x*scalarAt g.shiftNumerator x*(two*scalarAt g.shiftDenominator x)))
      (two*scalarAt g.shiftDenominator x+two*scalarAt g.shiftNumerator x+scalarAt T x*scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] le (succ (scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x))
      (scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x+
        scalarAt g.shiftNumerator x*scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)) :=
  left_arith _ _ _ _ _ _ hv hw (join_final_exponent g s₀ c T P x hv).andE₁
    (join_kernel_denominator g s₀ c T P (scalarAt T x) x) hTu

#print axioms join_kernel_numerator
#print axioms join_initial_exponent
#print axioms join_final_exponent
#print axioms join_witness_right
#print axioms join_witness_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoReach
