import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCongruence

/-!
# Two sufficient conditions for the retiming hypothesis

`NearRowsCofinal.retiming g s t N x` says that, at every node `i < N` with integer cutoff `k_i`,
the near power bound of the moving source of the cofinal near bound at the packed input `(k_i, x)`
implies the near power bound of the fixed source of the grid `g` at the cutoff `k_i`. This module
derives it, for arbitrary terms in an arbitrary context, from two explicit conditions at the nodes.

Write `y = (k, x)`; `W` for the moving source `movingSource s t` with centres `movingNeg s t`,
`movingPos s t`, all evaluated at `y`; and `D`, `P`, `M` for the remainder denominator and the two
signed numerators, with the index `W` on the moving side and `g` on the side of the grid.

* **Agreement** (`agreement g s t k x`): the seven equations

    `twist_s(y) = twist_g(x)`,  `leftModulus_s(y) = modulus_g(x)`,
    `mesh_W(y) = mesh_g(x)`,  `horizon_W(y) = horizon_g(x)`,
    `movingNeg(y) = centerNeg_g(x)`,  `movingPos(y) = centerPos_g(x)`,
    `t(y) = nearOrder_g(x) + 1`.

  `node_power_of_agreement` and `retiming_of_agreement` then transfer the bound by congruence
  (`NearRowsCongruence.near_power_congr`). The first two equations hold as soon as `s` reads the
  twist and the left modulus of the grid from the second coordinate
  (`PrimeRemainderWindowIntegerSmoothing.at_cutoff_field`). The other five say that the mesh, the
  factorial horizon, the two centre parts and the exponent of the configuration `atNear s k t`
  have, at every node cutoff `k`, the values stored in the grid. The grid side does not depend on
  `k`, and the moving side is computed from the scale `2 ^ ⌊blog k / (62501 + 214 t)⌋`, so this is
  a condition for windows whose node cutoffs lie in one scale block of `atNear`.

* **Domination** (`domination g s t k x`): `1 ≤ D_W`, the one-sided comparison
  `D_W · (P_g ∸ M_g) ≤ D_g · (P_W ∸ M_W)` of the cleared positive parts, and equal exponents.
  `power_of_domination`, `node_power_of_domination` and `retiming_of_domination` then transfer the
  bound by monotonicity of powers and cancellation of `D_W ^ (2t)`. No equation between meshes,
  horizons or centres is used.

* `near_rows_of_cofinal_agreement`, `near_rows_of_cofinal_domination`: the literal formula
  `nearRows g N x` from the hypotheses of the cofinal near bound and either condition.

Not proved here: `agreementRows` and `dominationRows` themselves. Domination without an error term
is not expected to hold between two different smoothing configurations; the comparison that is
expected has an additive error (from the two meshes, the two horizons and the two centre stages),
and absorbing it requires the moving exponent to exceed the exponent of the grid. That estimate is
not in the source and is not attempted here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsRetiming

open_ipra
open NearRowsCofinal
  (cutoffCoordinate guardRows movingNeg movingPos movingPower movingSource near_rows_of_cofinal
    retiming scalarAtCutoff)
open NearRowsCongruence (near_power_congr)
open NearRowsNodes (cutoffPower nearPower nodePower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nearRows)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Agreement of the field values -/

/-- The moving source, its centres and its exponent at the packed input `(k, x)` have the values
stored in the grid at `x`. -/
def agreement (g : Grid) (s : Inputs) (t : PTm 1) (k x : PTm n) : Fm PTm n :=
  (scalarAt s.twist (pairT k x) ≐ scalarAt g.source.twist x) ⋏
  (scalarAt s.leftModulus (pairT k x) ≐ scalarAt g.source.modulus x) ⋏
  (scalarAt (movingSource s t).mesh (pairT k x) ≐ scalarAt g.source.mesh x) ⋏
  (scalarAt (movingSource s t).horizon (pairT k x) ≐ scalarAt g.source.horizon x) ⋏
  (scalarAt (movingNeg s t) (pairT k x) ≐ scalarAt g.centerNeg x) ⋏
  (scalarAt (movingPos s t) (pairT k x) ≐ scalarAt g.centerPos x) ⋏
  (scalarAt t (pairT k x) ≐ succ (scalarAt g.nearOrder x))

/-- Agreement at every node of the window. -/
def agreementRows (g : Grid) (s : Inputs) (t : PTm 1) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ agreement g s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x))

/-- Under agreement the moving bound at `(k, x)` is the bound of the grid at the cutoff `k`. -/
theorem node_power_of_agreement (g : Grid) (s : Inputs) (t : PTm 1) (k x : PTm n)
    (ag : Γ ⊢[PRAAx] agreement g s t k x) (b : Γ ⊢[PRAAx] movingPower s t k x) :
    Γ ⊢[PRAAx] cutoffPower g k x := by
  have twist : Γ ⊢[PRAAx] scalarAt (movingSource s t).twist (pairT k x) ≐
      scalarAt (atCutoff g.source).twist (pairT k x) :=
    ag.andE₁.eqTrans (at_cutoff_field g.source.twist k x).eqSymm
  have modulus : Γ ⊢[PRAAx] scalarAt (movingSource s t).modulus (pairT k x) ≐
      scalarAt (atCutoff g.source).modulus (pairT k x) :=
    ag.andE₂.andE₁.eqTrans (at_cutoff_field g.source.modulus k x).eqSymm
  have cutoff : Γ ⊢[PRAAx] scalarAt (movingSource s t).cutoff (pairT k x) ≐
      scalarAt (atCutoff g.source).cutoff (pairT k x) := .eqRefl _
  have mesh : Γ ⊢[PRAAx] scalarAt (movingSource s t).mesh (pairT k x) ≐
      scalarAt (atCutoff g.source).mesh (pairT k x) :=
    ag.andE₂.andE₂.andE₁.eqTrans (at_cutoff_field g.source.mesh k x).eqSymm
  have horizon : Γ ⊢[PRAAx] scalarAt (movingSource s t).horizon (pairT k x) ≐
      scalarAt (atCutoff g.source).horizon (pairT k x) :=
    ag.andE₂.andE₂.andE₂.andE₁.eqTrans (at_cutoff_field g.source.horizon k x).eqSymm
  exact near_power_congr (movingSource s t) (atCutoff g.source) k k (scalarAt t (pairT k x))
    (succ (scalarAt g.nearOrder x)) (pairT k x) (pairT k x) _ _ _ _ twist modulus cutoff mesh horizon
    (.eqRefl k) ag.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ ag.andE₂.andE₂.andE₂.andE₂.andE₁
    ag.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ b

/-- **Retiming from agreement.** -/
theorem retiming_of_agreement (g : Grid) (s : Inputs) (t : PTm 1) (N x : PTm n)
    (agree : Γ ⊢[PRAAx] agreementRows g s t N x) : Γ ⊢[PRAAx] retiming g s t N x := by
  refine .allI (.impI (.impI ?_))
  have index : (movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) ::
      lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp1
  have moving : (movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) ::
      lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) := Prf.hyp0
  exact node_power_of_agreement g s t _ _ (agree.allOpen.wk.wk.impE index) moving

/-! ### Domination of the cleared positive parts -/

/-- A near power bound passes from a remainder `E_W / D_W` to a remainder `E_g / D_g` that it
dominates: `D_W · E_g ≤ D_g · E_W` with `1 ≤ D_W`. -/
theorem power_of_domination (k t w DW EW Dg Eg : PTm n)
    (pos : Γ ⊢[PRAAx] le one DW) (dom : Γ ⊢[PRAAx] le (DW*Eg) (Dg*EW))
    (b : Γ ⊢[PRAAx] le (pw k t*pw EW w) (pw DW w*k)) :
    Γ ⊢[PRAAx] le (pw k t*pw Eg w) (pw Dg w*k) := by
  have raised : Γ ⊢[PRAAx] le (pw DW w*pw Eg w) (pw Dg w*pw EW w) :=
    le_congr (pw_mul_bases DW Eg w) (pw_mul_bases Dg EW w) (pw_le_pw w dom)
  have first : Γ ⊢[PRAAx] le (pw DW w*(pw k t*pw Eg w)) (pw Dg w*(pw k t*pw EW w)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw k t) raised)
  have second : Γ ⊢[PRAAx] le (pw Dg w*(pw k t*pw EW w)) (pw DW w*(pw Dg w*k)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (pw Dg w) b)
  exact mul_le_cancel_at (Common.pos_of_one_le (pw_one_le pos w)) (le_trans first second)

/-- The cleared positive part of the grid's remainder at the cutoff `k` is at most that of the
moving source at `(k, x)`, the moving denominator is positive, and the exponents agree. -/
def domination (g : Grid) (s : Inputs) (t : PTm 1) (k x : PTm n) : Fm PTm n :=
  let y := pairT k x
  let W := movingSource s t
  let h := atCutoff g.source
  let EW := monus (remainderPos W y (scalarAt (movingNeg s t) y))
    (remainderNeg W y (scalarAt (movingPos s t) y))
  let Eg := monus (remainderPos h y (scalarAt g.centerNeg x)) (remainderNeg h y (scalarAt g.centerPos x))
  le one (remainderDen W y) ⋏ le (remainderDen W y*Eg) (remainderDen h y*EW) ⋏
    (scalarAt t y ≐ succ (scalarAt g.nearOrder x))

/-- Domination at every node of the window. -/
def dominationRows (g : Grid) (s : Inputs) (t : PTm 1) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ domination g s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x))

/-- Under domination the moving bound at `(k, x)` gives the bound of the grid at the cutoff `k`. -/
theorem node_power_of_domination (g : Grid) (s : Inputs) (t : PTm 1) (k x : PTm n)
    (dom : Γ ⊢[PRAAx] domination g s t k x) (b : Γ ⊢[PRAAx] movingPower s t k x) :
    Γ ⊢[PRAAx] cutoffPower g k x := by
  have exponent : Γ ⊢[PRAAx] scalarAt t (pairT k x) ≐ succ (scalarAt g.nearOrder x) :=
    dom.andE₂.andE₂
  have moved : Γ ⊢[PRAAx] nearPower (movingSource s t) k (succ (scalarAt g.nearOrder x)) (pairT k x)
      (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x)) :=
    near_power_congr (movingSource s t) (movingSource s t) k k (scalarAt t (pairT k x))
      (succ (scalarAt g.nearOrder x)) (pairT k x) (pairT k x) _ _ _ _ (.eqRefl _) (.eqRefl _)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl k) exponent (.eqRefl _) (.eqRefl _) b
  exact power_of_domination k (succ (scalarAt g.nearOrder x)) (two*succ (scalarAt g.nearOrder x))
    _ _ _ _ dom.andE₁ dom.andE₂.andE₁ moved

/-- **Retiming from domination.** -/
theorem retiming_of_domination (g : Grid) (s : Inputs) (t : PTm 1) (N x : PTm n)
    (dominate : Γ ⊢[PRAAx] dominationRows g s t N x) : Γ ⊢[PRAAx] retiming g s t N x := by
  refine .allI (.impI (.impI ?_))
  have index : (movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) ::
      lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp1
  have moving : (movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) ::
      lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) := Prf.hyp0
  exact node_power_of_domination g s t _ _ (dominate.allOpen.wk.wk.impE index) moving

/-! ### The near rows under either condition -/

/-- The near rows from the cofinal near bound when the moving configuration agrees with the grid at
every node. -/
theorem near_rows_of_cofinal_agreement (g : Grid) (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff g N x) (scalarAt g.source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows g G N x)
    (agree : Γ ⊢[PRAAx] agreementRows g s t N x) : Γ ⊢[PRAAx] nearRows g N x :=
  near_rows_of_cofinal g s t M G srcF srcG large hM scalar N x cap guard
    (retiming_of_agreement g s t N x agree)

/-- The near rows from the cofinal near bound when the moving remainder dominates the remainder of
the grid at every node. -/
theorem near_rows_of_cofinal_domination (g : Grid) (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff g N x) (scalarAt g.source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows g G N x)
    (dominate : Γ ⊢[PRAAx] dominationRows g s t N x) : Γ ⊢[PRAAx] nearRows g N x :=
  near_rows_of_cofinal g s t M G srcF srcG large hM scalar N x cap guard
    (retiming_of_domination g s t N x dominate)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsRetiming
