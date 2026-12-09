import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoReach

/-!
# How far left the continuation reaches: saturated against free numerator

Notation of `JoinNoGoReach` and `FreeNumeratorGrid`: the shift `u/v`, the kernel denominator `w`,
`T` the number of stages; the stage `t` of the anchored stage family has the kernel numerator `J_t`
over `W = w · 2v`, the kernel exponent `σ_t = J_t/W`, and the pole test of the stage `T` is read at
the **witness abscissa** `σ_T - u/v`. In the integer form used throughout:

  `σ_T - u/v ≥ 1`   iff  `W v + u W ≤ J_T v`,
  `σ_T - u/v < 1`   iff  `J_T v + 1 ≤ W v + u W`,
  `σ_T - u/v > 1/2` iff  `W v + 2 u W + 1 ≤ 2 J_T v`.

## The saturated grid cannot reach the strip from a capped start

On `saturatedGrid g T` (`j₀ = T u w`, `σ₀ = T u`) the radius-32 cap of the stage zero needs the
margin `2(32u + 2) ≤ T u` (`DecayCapJoin.block_cap₀`). `saturated_no_reach`: under that margin and
`u, v ≥ 1`, `T u (2v - 1) ≥ 2(u + v)` (`reach_arith`), so by `JoinNoGoReach.join_witness_right`
the witness abscissa is `≥ 1`: the capped saturated chain never tests a point of the critical strip.

## The free numerator

On the free grid (`j` free, `σ₀ = j/w`):

* `free_final_exponent`: under the non-saturation `room : T u w ≤ j · 2v`,
  `J_T + T u w = j · 2v`, i.e. `σ_T = σ₀ - T u/(2v)` exactly;
* `strip_example`: for `u = 1`, `v = 2`, `w = 1`, `j = 68`, `T = 267` (so `σ₀ = 68`,
  `σ_T = 5/4`, witness abscissa `3/4`): the free cap margin `2(32u + 2) w ≤ j` (`σ₀ ≥ 64u + 4`),
  the non-saturation `T u w ≤ j · 2v`, `0 < T`, and the witness abscissa strictly between `1/2` and
  `1`, all at once;
* `exampleGrid g₀`: `g₀` with these four fields; `example_strip`: the conclusion of `strip_example`
  for `exampleGrid g₀` and `T = 267` with no hypothesis.

The decay guard, the mass bound and the radius-32 cap read `σ₀` only through the margin
(`DecayCapWindow.stage_margin`, restated as `FreeNumeratorDecay.free_stage_margin`), so the free
chain (`FreeNumeratorJoin.free_decay_contradiction`) takes exactly the margin `2(32u + 2) w ≤ j`, the
guard `room` and `0 < T` among its arithmetic hypotheses, and `example_strip` discharges all three for
a witness abscissa inside the strip.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorReach

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SlackScheduleStage (kernelRoom)
open OneBlockJoin (joinStage)
open JoinNoGoReach (join_witness_right)
open FreeNumeratorGrid (freeStage free_kernel_numerator free_kernel_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The saturated grid -/

/-- `2(32u + 2) ≤ T u`, `u, v ≥ 1` give `2v + 2u + T u ≤ T u · 2v`. -/
theorem reach_arith (Tx u v : PTm n) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (margin : Γ ⊢[PRAAx] le (two*(num 32*u+two)) (Tx*u)) :
    Γ ⊢[PRAAx] le (two*v+two*u+Tx*u) (Tx*u*(two*v)) := by
  ipra_le sl margin*(2*sl hv+1)+128*𝔞 u*sl hv+62*sl hu+6*sl hv+64

/-- **The capped saturated chain does not reach the strip**: on the saturated join grid, the cap
margin `2(32u + 2) ≤ T u` and `u, v ≥ 1` put the witness abscissa at `σ_T - u/v ≥ 1`. -/
theorem saturated_no_reach (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)) (scalarAt T x*scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] le (scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x+
        scalarAt g.shiftNumerator x*scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x))
      (scalarAt (joinStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x) :=
  join_witness_right g s₀ c T P x hv (reach_arith _ _ _ hu hv margin)

/-! ### The free grid -/

/-- **The last stage of the free grid**: under the non-saturation, `J_T + T u w = j · 2v`
(`σ_T = σ₀ - T u/(2v)`). -/
theorem free_final_exponent (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x) :
    Γ ⊢[PRAAx] scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)+
        scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x) ≐
      scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x) := by
  have hJ := free_kernel_numerator (Γ := Γ) g s₀ c T P (scalarAt T x) x
  have hA : Γ ⊢[PRAAx] le (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x)) := room
  exact (congrAdd hJ (.eqRefl _)).eqTrans ((add_comm _ _).eqTrans (eq_add_of_le hA).eqSymm)

/-- **Cap margin, non-saturation and a witness in the strip, simultaneously**: for `u = 1`, `v = 2`,
`w = 1`, `j = 68`, `T = 267`: `2(32u + 2) w ≤ j`, `T u w ≤ j · 2v`, `0 < T`, and
`1/2 < σ_T - u/v < 1` (the witness abscissa is `3/4`). -/
theorem strip_example (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hu1 : Γ ⊢[PRAAx] scalarAt g.shiftNumerator x ≐ one)
    (hv2 : Γ ⊢[PRAAx] scalarAt g.shiftDenominator x ≐ two)
    (hw1 : Γ ⊢[PRAAx] scalarAt g.kernelDenominator x ≐ one)
    (hj : Γ ⊢[PRAAx] scalarAt g.kernelNumerator x ≐ num 68)
    (hT : Γ ⊢[PRAAx] scalarAt T x ≐ num 267) :
    Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
        (scalarAt g.kernelNumerator x) ⋏
      kernelRoom g (scalarAt T x) x ⋏
      lt zero (scalarAt T x) ⋏
      le (succ (scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x+
          two*(scalarAt g.shiftNumerator x*scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x))))
        (two*(scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x)) ⋏
      le (succ (scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x))
        (scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)*scalarAt g.shiftDenominator x+
          scalarAt g.shiftNumerator x*scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)) := by
  let J := scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT (scalarAt T x) x)
  let W := scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT (scalarAt T x) x)
  -- the margin
  have margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x) := by
    have h : Γ ⊢[PRAAx] le (two*(num 32*one+two)*one) (num 68) :=
      le_congr (by ipra_ring) (.eqRefl _) (le_refl (num 68))
    exact le_congr (congrMul (congrMul (.eqRefl two) (congrAdd (congrMul (.eqRefl _) hu1.eqSymm) (.eqRefl two)))
      hw1.eqSymm) hj.eqSymm h
  -- the non-saturation
  have room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x := by
    have h : Γ ⊢[PRAAx] le (num 267*(one*one)) (num 68*(two*two)) := by ipra_le 5
    exact le_congr (congrMul hT.eqSymm (congrMul hu1.eqSymm hw1.eqSymm)) (congrMul hj.eqSymm (congrMul (.eqRefl two) hv2.eqSymm)) h
  -- `0 < T`
  have hT0 : Γ ⊢[PRAAx] lt zero (scalarAt T x) := by
    have h : Γ ⊢[PRAAx] lt zero (num 267) := by
      show Γ ⊢[PRAAx] le (succ zero) (num 267)
      ipra_le 266
    exact lt_congr (.eqRefl _) hT.eqSymm h
  -- the last stage, in numerals
  have e := free_final_exponent g s₀ c T P x room
  have e' : Γ ⊢[PRAAx] J+num 267*(one*one) ≐ num 68*(two*two) :=
    (congrAdd (.eqRefl J) (congrMul hT.eqSymm (congrMul hu1.eqSymm hw1.eqSymm))).eqTrans
      (e.eqTrans (congrMul hj (congrMul (.eqRefl two) hv2)))
  have eW : Γ ⊢[PRAAx] W ≐ one*(two*two) :=
    (free_kernel_denominator g s₀ c T P (scalarAt T x) x).eqTrans (congrMul hw1 (congrMul (.eqRefl two) hv2))
  -- above one half
  have half : Γ ⊢[PRAAx] le (succ ((one*(two*two))*two+two*(one*(one*(two*two))))) (two*(J*two)) := by
    ipra_le 3 with 4*natEq e'
  have half' := le_congr
    (congrSucc (congrAdd (congrMul eW hv2) (congrMul (.eqRefl two) (congrMul hu1 eW)))).eqSymm
    (congrMul (.eqRefl two) (congrMul (.eqRefl J) hv2)).eqSymm half
  -- below one
  have below : Γ ⊢[PRAAx] le (succ (J*two)) ((one*(two*two))*two+one*(one*(two*two))) := by
    ipra_le 1 with -2*natEq e'
  have below' := le_congr (congrSucc (congrMul (.eqRefl J) hv2)).eqSymm
    (congrAdd (congrMul eW hv2) (congrMul hu1 eW)).eqSymm below
  exact .andI margin (.andI room (.andI hT0 (.andI half' below')))

/-- The base grid `g₀` with `u = 1`, `v = 2`, `w = 1`, `j = 68`. -/
def exampleGrid (g₀ : Grid) : Grid :=
  { g₀ with shiftNumerator := one, shiftDenominator := two, kernelDenominator := one, kernelNumerator := num 68 }

/-- **`strip_example` with no hypothesis**: on `exampleGrid g₀` with `T = 267` stages, the free cap
margin, the non-saturation, `0 < T` and a witness abscissa (`3/4`) inside the strip. -/
theorem example_strip (g₀ : Grid) (s₀ : Inputs) (c P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*(num 32*scalarAt (exampleGrid g₀).shiftNumerator x+two)*scalarAt (exampleGrid g₀).kernelDenominator x)
        (scalarAt (exampleGrid g₀).kernelNumerator x) ⋏
      kernelRoom (exampleGrid g₀) (scalarAt (num 267) x) x ⋏
      lt zero (scalarAt (num 267) x) ⋏
      le (succ (scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelDenominator (pairT (scalarAt (num 267) x) x)*
            scalarAt (exampleGrid g₀).shiftDenominator x+
          two*(scalarAt (exampleGrid g₀).shiftNumerator x*
            scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelDenominator (pairT (scalarAt (num 267) x) x))))
        (two*(scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelNumerator (pairT (scalarAt (num 267) x) x)*
          scalarAt (exampleGrid g₀).shiftDenominator x)) ⋏
      le (succ (scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelNumerator (pairT (scalarAt (num 267) x) x)*
          scalarAt (exampleGrid g₀).shiftDenominator x))
        (scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelDenominator (pairT (scalarAt (num 267) x) x)*
            scalarAt (exampleGrid g₀).shiftDenominator x+
          scalarAt (exampleGrid g₀).shiftNumerator x*
            scalarAt (freeStage (exampleGrid g₀) s₀ c (num 267) P).kernelDenominator (pairT (scalarAt (num 267) x) x)) := by
  have e68 : scalarAt (num 68 : PTm 1) x = num 68 := by simp only [scalarAt, LeanProofs.IPRA.PTm.subst_num]
  have e267 : scalarAt (num 267 : PTm 1) x = num 267 := by simp only [scalarAt, LeanProofs.IPRA.PTm.subst_num]
  have e1 : scalarAt (one : PTm 1) x = one := by
    simp only [scalarAt, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have e2 : scalarAt (two : PTm 1) x = two := by
    simp only [scalarAt, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact strip_example (exampleGrid g₀) s₀ c (num 267) P x
    (by show Γ ⊢[PRAAx] scalarAt (one : PTm 1) x ≐ one; rw [e1]; exact .eqRefl _)
    (by show Γ ⊢[PRAAx] scalarAt (two : PTm 1) x ≐ two; rw [e2]; exact .eqRefl _)
    (by show Γ ⊢[PRAAx] scalarAt (one : PTm 1) x ≐ one; rw [e1]; exact .eqRefl _)
    (by show Γ ⊢[PRAAx] scalarAt (num 68 : PTm 1) x ≐ num 68; rw [e68]; exact .eqRefl _)
    (by rw [e267]; exact .eqRefl _)

#print axioms reach_arith
#print axioms saturated_no_reach
#print axioms free_final_exponent
#print axioms strip_example
#print axioms example_strip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorReach
