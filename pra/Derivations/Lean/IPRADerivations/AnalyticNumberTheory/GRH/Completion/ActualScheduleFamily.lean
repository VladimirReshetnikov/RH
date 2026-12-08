import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleWindow

/-!
# The stage family of grids: how the stage enters the actual quadrature

In `ActualLaplaceIteration` the quadrature of the stage `t` is the quadrature of ONE grid `g` at
the datum `(t,x)`: the Taylor polynomial is `buffer (weightBody g) (argumentBody g) d M (t,x)`,
whose coefficients are the sums over the nodes `i < M` of
`weight g i (t,x) · (argument g i (t,x))^j / j!`. The datum enters `weight` and `argument` only as
the argument of the programs of the grid (`scalarAt c (t,x)` for the thirteen fields of `Grid` and
the five fields of its source). Nothing in `Grid` separates a stage from the rest of the datum, so
whether the quadrature moves with the stage is a property of these programs. If none of them reads
the first coordinate, the quadratures of all stages coincide and the chart overlap of consecutive
stages (`ActualScheduleAssembly.quadratureOverlap`) is false in general.

The kernel of the node `n_i/b` is `sample q n_i b j w`, an approximation of `(b/n_i)^(j/w)`, with
`j/w` the quotient of the fields `kernelNumerator`, `kernelDenominator`; the Taylor argument is
`(u/v) · log(n_i/b)` with the shift `u/v`. In the normalized coordinate `z` of the pilot the
polynomial of the stage `t` is `∑_i w_i (n_i/b)^(-σ_t + (u/v) z)`, and the next centre is
`z = 1/2`. The stage family therefore keeps every program of a base grid `g₀` at the datum `x`
and lowers the kernel exponent by half the shift per stage:

  `σ_t = j₀/w₀ - t · u₀/(2 v₀) = (j₀ · 2v₀ ∸ t · u₀ w₀) / (w₀ · 2v₀)`.

* `atDatum c`: the program `c` of the base datum read at the stage datum (`at_stage`);
* `stageGrid g₀`: the grid whose fields are `atDatum` of the fields of `g₀`, except
  `kernelNumerator = j₀ · 2v₀ ∸ t · u₀ w₀` and `kernelDenominator = w₀ · 2v₀`
  (`kernel_numerator_at`, `kernel_denominator_at`);
* `kernel_step`: while `(t+1) · u₀ w₀ ≤ j₀ · 2v₀`, the numerator of the stage `t` is the numerator
  of the stage `t+1` plus `u₀ w₀`: the exponent drops by exactly `u₀/(2v₀)`;
* `stage_free`: `ActualScheduleWindow.stageFree (stageGrid g₀) t x`, with no hypothesis;
* `source_ready_stage`: `sourceReady (stageGrid g₀) (t,x)` from `sourceReady g₀ x`;
* `grid_guards_stage`: `ActualScheduleWindow.gridGuards (stageGrid g₀) A t x` from `1 ≤ u₀` and
  the horizon inequality `2 · 2^(baseDoublings g₀ A x) · (b₀ · m₀) ≤ H₀!` of the base grid.

Not proved here: the chart overlap of consecutive stages for `stageGrid g₀`. It needs the
comparison of `sample q n b j' w'` with `sample q n b j w` times the truncated exponential of half
the Taylor argument, for `j'/w' = j/w - u/(2v)` (no such estimate exists in the tree; the kernel
is the exponential of the named logarithm, the Taylor argument is the harmonic approximation
`logPoint` of the logarithm, compared in `PrimeRemainderDyadicLaplaceLogNode.log_against_name`),
and a bound for the recentred coefficients above the degree of the next stage (see
`ActualScheduleAssembly`). The near rows of `stageGrid g₀` are not derived from those of `g₀`
either; they do not involve the kernel.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ActualScheduleWindow (doublings gridGuards stageFree)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Programs of the base datum at a stage datum -/

/-- The program `c` of the base datum, read at the second coordinate of a stage datum. -/
def atDatum (c : PTm 1) : PTm 1 := scalarAt c (sndT (var 0))

theorem at_datum (c : PTm 1) (y : PTm n) : scalarAt (atDatum c) y = scalarAt c (sndT y) := by
  simp only [atDatum,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]

theorem scalar_congr (c : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt c x ≐ scalarAt c y :=
  Prf.eqCongr c (fun _ => h)

/-- At the stage datum `(t,x)` the program reads `x`. -/
theorem at_stage (c : PTm 1) (t x : PTm n) : Γ ⊢[PRAAx] scalarAt (atDatum c) (pairT t x) ≐ scalarAt c x := by
  rw [at_datum]
  exact scalar_congr c (snd_pair t x)

/-! ### The stage family -/

/-- The numerator of the kernel exponent of the stage `t`: `j₀ · 2v₀ ∸ t · u₀ w₀`. -/
def stageNumerator (g₀ : Grid) : PTm 1 :=
  monus (atDatum g₀.kernelNumerator*(two*atDatum g₀.shiftDenominator))
    (fstT (var 0)*(atDatum g₀.shiftNumerator*atDatum g₀.kernelDenominator))

/-- The denominator of the kernel exponent: `w₀ · 2v₀`. -/
def stageDenominator (g₀ : Grid) : PTm 1 := atDatum g₀.kernelDenominator*(two*atDatum g₀.shiftDenominator)

/-- The stage family of the base grid `g₀`: every program reads the base datum, and the kernel
exponent of the stage `t` is `j₀/w₀ - t · u₀/(2v₀)`. -/
def stageGrid (g₀ : Grid) : Grid where
  source :=
    { twist := atDatum g₀.source.twist
      modulus := atDatum g₀.source.modulus
      cutoff := atDatum g₀.source.cutoff
      mesh := atDatum g₀.source.mesh
      horizon := atDatum g₀.source.horizon }
  offset := atDatum g₀.offset
  gridClock := atDatum g₀.gridClock
  logClock := atDatum g₀.logClock
  nearOrder := atDatum g₀.nearOrder
  centerNeg := atDatum g₀.centerNeg
  centerPos := atDatum g₀.centerPos
  barrierClock := atDatum g₀.barrierClock
  kernelClock := atDatum g₀.kernelClock
  kernelNumerator := stageNumerator g₀
  kernelDenominator := stageDenominator g₀
  shiftNumerator := atDatum g₀.shiftNumerator
  shiftDenominator := atDatum g₀.shiftDenominator

private theorem numerator_read (g₀ : Grid) (y : PTm n) :
    scalarAt (stageNumerator g₀) y =
      monus (scalarAt (atDatum g₀.kernelNumerator) y*(two*scalarAt (atDatum g₀.shiftDenominator) y))
        (fstT y*(scalarAt (atDatum g₀.shiftNumerator) y*scalarAt (atDatum g₀.kernelDenominator) y)) := by
  simp [stageNumerator,scalarAt,two,one]

private theorem denominator_read (g₀ : Grid) (y : PTm n) :
    scalarAt (stageDenominator g₀) y =
      scalarAt (atDatum g₀.kernelDenominator) y*(two*scalarAt (atDatum g₀.shiftDenominator) y) := by
  simp [stageDenominator,scalarAt,two,one]

/-- The kernel denominator of every stage is `w₀ · 2v₀`. -/
theorem kernel_denominator_at (g₀ : Grid) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (stageGrid g₀).kernelDenominator (pairT t x) ≐
      scalarAt g₀.kernelDenominator x*(two*scalarAt g₀.shiftDenominator x) := by
  show Γ ⊢[PRAAx] scalarAt (stageDenominator g₀) (pairT t x) ≐ _
  rw [denominator_read]
  exact congrMul (at_stage _ t x) (congrMul (.eqRefl _) (at_stage _ t x))

/-- The kernel numerator of the stage `t` is `j₀ · 2v₀ ∸ t · u₀ w₀`. -/
theorem kernel_numerator_at (g₀ : Grid) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (stageGrid g₀).kernelNumerator (pairT t x) ≐
      monus (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x))
        (t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x)) := by
  show Γ ⊢[PRAAx] scalarAt (stageNumerator g₀) (pairT t x) ≐ _
  rw [numerator_read]
  exact congrMonus (congrMul (at_stage _ t x) (congrMul (.eqRefl _) (at_stage _ t x)))
    (congrMul (fst_pair t x) (congrMul (at_stage _ t x) (at_stage _ t x)))

/-- One stage lowers the kernel exponent by half the shift: while the exponent of the stage `t+1`
is not truncated, the numerator of the stage `t` is the numerator of the stage `t+1` plus
`u₀ w₀`, over the common denominator `w₀ · 2v₀`. -/
theorem kernel_step (g₀ : Grid) (t x : PTm n)
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
      (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x))) :
    Γ ⊢[PRAAx] scalarAt (stageGrid g₀).kernelNumerator (pairT t x) ≐
      scalarAt (stageGrid g₀).kernelNumerator (pairT (succ t) x)+
        scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x := by
  let c := scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x
  let a := scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)
  have split : Γ ⊢[PRAAx] a ≐ succ t*c+monus a (succ t*c) := eq_add_of_le room
  have lower : Γ ⊢[PRAAx] monus a (t*c) ≐ monus a (succ t*c)+c :=
    Common.monus_of_eq (split.eqTrans (by ipra_ring))
  exact (kernel_numerator_at g₀ t x).eqTrans
    (lower.eqTrans (congrAdd (kernel_numerator_at g₀ (succ t) x).eqSymm (.eqRefl c)))

/-! ### The guards of the schedule on the stage family -/

/-- The nodes and the shift of the stage family do not move with the stage. -/
theorem stage_free (g₀ : Grid) (t x : PTm n) : Γ ⊢[PRAAx] stageFree (stageGrid g₀) t x :=
  .andI ((at_stage g₀.gridClock t x).eqTrans (at_stage g₀.gridClock zero x).eqSymm)
    (.andI ((at_stage g₀.shiftNumerator t x).eqTrans (at_stage g₀.shiftNumerator zero x).eqSymm)
      ((at_stage g₀.shiftDenominator t x).eqTrans (at_stage g₀.shiftDenominator zero x).eqSymm))

/-- The source of the stage family is ready at every stage if the base source is. -/
theorem source_ready_stage (g₀ : Grid) (t x : PTm n) (h : Γ ⊢[PRAAx] sourceReady g₀ x) :
    Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT t x) := by
  have clock : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).logClock (pairT t x) ≐ scalarAt g₀.logClock x := at_stage _ t x
  have mesh : Γ ⊢[PRAAx] GammaEulerConstantName.mesh (scalarAt g₀.logClock x) ≐
      GammaEulerConstantName.mesh (scalarAt (stageGrid g₀).logClock (pairT t x)) :=
    congrMul (.eqRefl _) (congrAp2 powF clock.eqSymm (.eqRefl two))
  exact .andI (le_congr (at_stage g₀.gridClock t x).eqSymm clock.eqSymm h.andE₁)
    (.andI (le_congr (.eqRefl _) (at_stage g₀.source.modulus t x).eqSymm h.andE₂.andE₁)
      (.andI (le_congr (.eqRefl _) (at_stage g₀.shiftDenominator t x).eqSymm h.andE₂.andE₂.andE₁)
        ((at_stage g₀.source.mesh t x).eqTrans (h.andE₂.andE₂.andE₂.eqTrans mesh))))

/-- The number of doublings of the window schedule, written with the shift of the base grid. -/
def baseDoublings (g₀ : Grid) (A x : PTm n) : PTm n :=
  two+quo (two*A*scalarAt g₀.shiftDenominator x) (succ (pred (scalarAt g₀.shiftNumerator x)))

theorem doublings_stage (g₀ : Grid) (A x : PTm n) :
    Γ ⊢[PRAAx] doublings (stageGrid g₀) A x ≐ baseDoublings g₀ A x := by
  have hv : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).shiftDenominator (pairT zero x) ≐ scalarAt g₀.shiftDenominator x :=
    at_stage _ zero x
  have hu : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).shiftNumerator (pairT zero x) ≐ scalarAt g₀.shiftNumerator x :=
    at_stage _ zero x
  exact congrAdd (.eqRefl two) (congrAp2 quoF (congrMul (.eqRefl (two*A)) hv) (congrSucc (congrPred hu)))

/-- The guards of the window schedule on the stage family, from the positivity of the shift and
the horizon inequality of the base grid at the datum `x`:
`2 · 2^(baseDoublings g₀ A x) · (b₀ · m₀) ≤ H₀!`. -/
theorem grid_guards_stage (g₀ : Grid) (A t x : PTm n)
    (pos : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftNumerator x))
    (large : Γ ⊢[PRAAx] le (two*(pw two (baseDoublings g₀ A x)*(nodeDen g₀ x*meshScale g₀ x)))
      (fact (scalarAt g₀.source.horizon x))) :
    Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t x := by
  let y := pairT t x
  have hgrid : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).gridClock y ≐ scalarAt g₀.gridClock x := at_stage _ t x
  have hlog : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).logClock y ≐ scalarAt g₀.logClock x := at_stage _ t x
  have hhor : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).source.horizon y ≐ scalarAt g₀.source.horizon x := at_stage _ t x
  have hnum : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).shiftNumerator y ≐ scalarAt g₀.shiftNumerator x := at_stage _ t x
  have den : Γ ⊢[PRAAx] nodeDen g₀ x ≐ nodeDen (stageGrid g₀) y := congrAp2 powF hgrid.eqSymm (.eqRefl two)
  have scale : Γ ⊢[PRAAx] meshScale g₀ x ≐ meshScale (stageGrid g₀) y :=
    congrMul (.eqRefl (num 4)) (congrAp2 powF (congrMonus hlog.eqSymm hgrid.eqSymm) (.eqRefl two))
  have horizon : Γ ⊢[PRAAx] fact (scalarAt g₀.source.horizon x) ≐ fact (scalarAt (stageGrid g₀).source.horizon y) :=
    congrAp2 factF hhor.eqSymm (.eqRefl zero)
  have power : Γ ⊢[PRAAx] pw two (baseDoublings g₀ A x) ≐ pw two (doublings (stageGrid g₀) A x) :=
    congrAp2 powF (doublings_stage g₀ A x).eqSymm (.eqRefl two)
  exact .andI (stage_free g₀ t x)
    (.andI (le_congr (.eqRefl _) hnum.eqSymm pos)
      (le_congr (congrMul (.eqRefl two) (congrMul power (congrMul den scale))) horizon large))

#print axioms kernel_step
#print axioms doublings_stage
#print axioms stage_free
#print axioms source_ready_stage
#print axioms grid_guards_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleFamily
