import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaWindowSelection
import IPRADerivations.Core.SumSplit

/-! The fixed surplus of sixteen in the gamma order absorbs the growth
of the place ratio and the two tails. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The moment order `b+16` for tolerance `1/a^b`. -/
def order (b : PTm n) : PTm n := num 15+succ b

/-- Pay the signed moment and both tails by the central mass. The equality
`U*D = E*a^b` expresses a tolerance of `1/a^b` for remainders whose
numerators include the extra scale `D`. For the gamma grid, `D = S`
accounts for the denominator used in the row growth bound. -/
theorem moment_gap_scaled (a b C U c E D Bf Bg J m Fp Fn Gp Gn M : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hUpos : Γ ⊢[PRAAx] le one U)
    (hU : Γ ⊢[PRAAx] U*D ≐ E*pw a b)
    (hc : Γ ⊢[PRAAx] le c (U*pw a (num 12)))
    (hf : Γ ⊢[PRAAx] le Fp (Fn+Bf)) (hg : Γ ⊢[PRAAx] le Gn (Gp+Bg))
    (hM : Γ ⊢[PRAAx] le (m*pw a (order b)) M)
    (bound : Γ ⊢[PRAAx] lt (Bf+Bg+two*C*J) (D*m*a)) :
    Γ ⊢[PRAAx] lt (U*Fp+c*Gn+C*(U+c)*pw a (num 3)*J)
      (U*Fn+c*Gp+E*M) := by
  let A₁₂ := pw a (num 12)
  let A₃ := pw a (num 3)
  let A₁₅ := pw a (num 15)
  let Ab := pw a b
  let T := Bf+Bg+two*C*J
  have pow12 : Γ ⊢[PRAAx] le one A₁₂ :=
    le_congr (pw_zero a) (.eqRefl _) (pw_le_pw_exp ha (zero_le (num 12)))
  have pow15 : Γ ⊢[PRAAx] le one A₁₅ :=
    le_congr (pw_zero a) (.eqRefl _) (pw_le_pw_exp ha (zero_le (num 15)))
  have U12 : Γ ⊢[PRAAx] le U (U*A₁₂) :=
    le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U pow12)
  have exp15 : Γ ⊢[PRAAx] A₁₂*A₃ ≐ A₁₅ :=
    (pw_add a (num 12) (num 3)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  have ratio : Γ ⊢[PRAAx] le (U+c) (two*(U*A₁₂)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ U12 hc)
  have tails : Γ ⊢[PRAAx] le (C*(U+c)*A₃*J) (U*A₁₅*(two*C*J)) :=
    le_congr (by ipra_ring) (by ipra_lc 𝔞 U * 𝔞 (two*C*J) * natEq exp15)
      (mul_le_mul_left (C*A₃*J) ratio)
  have powers : Γ ⊢[PRAAx] le (num 12) (num 15) := by
    exact le_of_eq_add (d := num 3) (by ipra_ring)
  have U15 : Γ ⊢[PRAAx] le U (U*A₁₅) :=
    le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U pow15)
  have c15 : Γ ⊢[PRAAx] le c (U*A₁₅) :=
    le_trans hc (mul_le_mul_left U (pw_le_pw_exp ha powers))
  have signed : Γ ⊢[PRAAx] le (U*Fp+c*Gn) ((U*Fn+c*Gp)+(U*Bf+c*Bg)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (mul_le_mul_left U hf) (mul_le_mul_left c hg))
  have excess : Γ ⊢[PRAAx] le ((U*Bf+c*Bg)+(C*(U+c)*A₃*J)) (U*A₁₅*T) := by
    exact le_congr (.eqRefl _) (by unfold T; ipra_ring)
      (add_le_add₂ (add_le_add₂ (mul_le_mul_right Bf U15) (mul_le_mul_right Bg c15)) tails)
  have coefficient : Γ ⊢[PRAAx] le one (U*A₁₅) := Common.one_le_mul _ _ hUpos pow15
  have expFull : Γ ⊢[PRAAx] pw a (order b) ≐ A₁₅*(Ab*a) :=
    (pw_add a (num 15) (succ b)).eqTrans (congrMul (.eqRefl _) (pw_succ a b))
  have available : Γ ⊢[PRAAx] lt (U*A₁₅*T) (E*M) := by
    have strict : Γ ⊢[PRAAx] lt (U*A₁₅*T) (U*A₁₅*(D*m*a)) :=
      Order.mul_lt_mul_left coefficient bound
    have rearrange : Γ ⊢[PRAAx] U*A₁₅*(D*m*a) ≐ (U*D)*(m*(A₁₅*a)) := by ipra_ring
    have substitute : Γ ⊢[PRAAx] (U*D)*(m*(A₁₅*a)) ≐ (E*Ab)*(m*(A₁₅*a)) :=
      congrMul hU (.eqRefl _)
    have group : Γ ⊢[PRAAx] (E*Ab)*(m*(A₁₅*a)) ≐ E*(m*(A₁₅*(Ab*a))) := by ipra_ring
    have right := rearrange.eqTrans (substitute.eqTrans (group.eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) expFull.eqSymm))))
    exact lt_of_lt_of_le (lt_congr (.eqRefl _) right strict) (mul_le_mul_left E hM)
  have charged : Γ ⊢[PRAAx] le (U*Fp+c*Gn+C*(U+c)*A₃*J) (U*Fn+c*Gp+U*A₁₅*T) := by
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (C*(U+c)*A₃*J) signed))
      (add_le_add_left (U*Fn+c*Gp) excess)
  exact lt_of_le_of_lt charged
    (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (U*Fn+c*Gp) available))

/-- Pay the signed moment and both tails by the central mass. Here `U = E*a^b`
clears the tolerance denominator. The four moment numerators and central
mass already contain the factor `a^(b+16)`, while `J` is an upper bound
for the two polynomial tails on the same remaining scale. -/
theorem moment_gap (a b C U c E Bf Bg J m Fp Fn Gp Gn M : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hU : Γ ⊢[PRAAx] U ≐ E*pw a b)
    (hc : Γ ⊢[PRAAx] le c (U*pw a (num 12)))
    (hf : Γ ⊢[PRAAx] le Fp (Fn+Bf)) (hg : Γ ⊢[PRAAx] le Gn (Gp+Bg))
    (hM : Γ ⊢[PRAAx] le (m*pw a (order b)) M)
    (bound : Γ ⊢[PRAAx] lt (Bf+Bg+two*C*J) (m*a)) :
    Γ ⊢[PRAAx] lt (U*Fp+c*Gn+C*(U+c)*pw a (num 3)*J)
      (U*Fn+c*Gp+E*M) := by
  have power : Γ ⊢[PRAAx] le one (pw a b) :=
    le_congr (pw_zero a) (.eqRefl _) (pw_le_pw_exp ha (zero_le b))
  have hUpos := le_congr (.eqRefl _) hU.eqSymm (Common.one_le_mul _ _ hE power)
  exact moment_gap_scaled a b C U c E one Bf Bg J m Fp Fn Gp Gn M ha hUpos
    ((Common.mul_one_right U).eqTrans hU) hc hf hg hM
    (lt_congr (.eqRefl _) (congrMul (one_mul m).eqSymm (.eqRefl _)) bound)

open SignedGammaWindow (kernelWeight tailWeight)
open SignedGammaWindowSelection (Grid centralBit paidRow targetRow)

private def scaledBody (s : PTm 1) (f : PTm 2) : PTm 2 := Grid.scalarAt s (var 1)*f

private theorem sum_scaledBody (s : PTm 1) (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledBody s f)) N x ≐ Grid.scalarAt s x*ap2 (sumF f) N x := by
  refine sum_scale_bounded (scaledBody s f) f N _ x x (.allI (.impI ?_))
  simp only [scaledBody, inst2, PTm.subst_mul, Grid.scalarAt, Syn.shift, Syn.subst_subst,
    Syn.subst_var, Matrix.cons_val_one]
  exact .eqRefl _

private def weightedBody (grid : Grid) (f : PTm 2) : PTm 2 :=
  f*(pw (Grid.scalarAt grid.scale (var 1)) (Grid.scalarAt grid.order (var 1))*
    kernelWeight (var 0) (Grid.scalarAt grid.denominator (var 1)) (Grid.scalarAt grid.order (var 1)) grid.weight)

private def tailBody (grid : Grid) : PTm 2 :=
  tailWeight (var 0) (Grid.scalarAt grid.denominator (var 1)) (Grid.scalarAt grid.order (var 1)) grid.weight

private def centralBody (grid : Grid) : PTm 2 :=
  weightedBody grid (centralBit (var 0) (Grid.scalarAt grid.denominator (var 1)))

/-- The moment of one unsigned remainder column, with the order power included. -/
def componentMoment (grid : Grid) (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (sumF (weightedBody grid f)) N x

/-- The actual tail sum at the same scale, before charging the growth coefficient. -/
def tailMass (grid : Grid) (N x : PTm n) : PTm n := ap2 (sumF (tailBody grid)) N x

/-- The kernel sum restricted to the central interval, with the order power included. -/
def centralMass (grid : Grid) (N x : PTm n) : PTm n := ap2 (sumF (centralBody grid)) N x

private def tailScale (grid : Grid) : PTm 1 :=
  grid.growth*(grid.multiplier+grid.place)*pw grid.scale (num 3)

private theorem paidColumn_sum (grid : Grid) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF grid.paidColumn) N x ≐
      Grid.scalarAt grid.multiplier x*componentMoment grid grid.fpos N x+
      Grid.scalarAt grid.place x*componentMoment grid grid.gneg N x+
      Grid.scalarAt (tailScale grid) x*tailMass grid N x := by
  let f := weightedBody grid grid.fpos
  let g := weightedBody grid grid.gneg
  let p := scaledBody grid.multiplier f
  let q := scaledBody grid.place g
  let r := scaledBody (tailScale grid) (tailBody grid)
  have rows := sum_congr_bounded (Γ := Γ) grid.paidColumn (addBody (addBody p q) r) x x N
    (.allI (.impI (by
      simp only [Grid.paidColumn, p, q, r, f, g, addBody, scaledBody, weightedBody, tailBody,
        tailScale, paidRow, Grid.scalarAt, inst2, PTm.subst_mul, PTm.subst_add, subst_ap2,
        PTm.subst_num, Syn.subst_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      ipra_ring)))
  exact rows.eqTrans ((sum_add (addBody p q) r N x).eqTrans
    (congrAdd ((sum_add p q N x).eqTrans (congrAdd (sum_scaledBody _ _ N x) (sum_scaledBody _ _ N x)))
      (sum_scaledBody _ _ N x)))

private theorem targetColumn_sum (grid : Grid) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF grid.targetColumn) N x ≐
      Grid.scalarAt grid.multiplier x*componentMoment grid grid.fneg N x+
      Grid.scalarAt grid.place x*componentMoment grid grid.gpos N x+
      Grid.scalarAt grid.tolerance x*centralMass grid N x := by
  let f := weightedBody grid grid.fneg
  let g := weightedBody grid grid.gpos
  let p := scaledBody grid.multiplier f
  let q := scaledBody grid.place g
  let r := scaledBody grid.tolerance (centralBody grid)
  have rows := sum_congr_bounded (Γ := Γ) grid.targetColumn (addBody (addBody p q) r) x x N
    (.allI (.impI (by
      simp only [Grid.targetColumn, p, q, r, f, g, addBody, scaledBody, weightedBody, centralBody,
        targetRow, inst2, PTm.subst_mul, PTm.subst_add]
      ipra_ring)))
  exact rows.eqTrans ((sum_add (addBody p q) r N x).eqTrans
    (congrAdd ((sum_add p q N x).eqTrans (congrAdd (sum_scaledBody _ _ N x) (sum_scaledBody _ _ N x)))
      (sum_scaledBody _ _ N x)))

/-- The signed moment estimates and the central mass allowance give the strict
comparison of the actual columns searched by the cutoff selector. -/
theorem grid_moment_gap_scaled (grid : Grid) (N x b D Bf Bg m : PTm n)
    (ha : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] Grid.scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] Grid.scalarAt grid.multiplier x*D ≐
      Grid.scalarAt grid.tolerance x*pw (Grid.scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (Grid.scalarAt grid.place x)
      (Grid.scalarAt grid.multiplier x*pw (Grid.scalarAt grid.scale x) (num 12)))
    (hf : Γ ⊢[PRAAx] le (componentMoment grid grid.fpos N x) (componentMoment grid grid.fneg N x+Bf))
    (hg : Γ ⊢[PRAAx] le (componentMoment grid grid.gneg N x) (componentMoment grid grid.gpos N x+Bg))
    (hM : Γ ⊢[PRAAx] le (m*pw (Grid.scalarAt grid.scale x) (Grid.scalarAt grid.order x))
      (centralMass grid N x))
    (bound : Γ ⊢[PRAAx] lt (Bf+Bg+two*Grid.scalarAt grid.growth x*tailMass grid N x)
      (D*m*Grid.scalarAt grid.scale x)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF grid.paidColumn) N x) (ap2 (sumF grid.targetColumn) N x) := by
  let a := Grid.scalarAt grid.scale x
  let U := Grid.scalarAt grid.multiplier x
  let c := Grid.scalarAt grid.place x
  let E := Grid.scalarAt grid.tolerance x
  let C := Grid.scalarAt grid.growth x
  have central := le_congr (congrMul (.eqRefl m) (congrAp2 powF hk (.eqRefl a))) (.eqRefl _) hM
  have gap := moment_gap_scaled a b C U c E D Bf Bg (tailMass grid N x) m
    (componentMoment grid grid.fpos N x) (componentMoment grid grid.fneg N x)
    (componentMoment grid grid.gpos N x) (componentMoment grid grid.gneg N x)
    (centralMass grid N x) ha hUpos hU hc hf hg central bound
  have paid := paidColumn_sum (Γ := Γ) grid N x
  simp only [tailScale, Grid.scalarAt, PTm.subst_mul, PTm.subst_add, subst_ap2, PTm.subst_num] at paid
  exact lt_congr paid.eqSymm (targetColumn_sum grid N x).eqSymm gap

/-- The signed moment estimates and the central mass allowance give the strict
comparison of the actual columns searched by the cutoff selector. -/
theorem grid_moment_gap (grid : Grid) (N x b Bf Bg m : PTm n)
    (ha : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.scale x))
    (hE : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.tolerance x))
    (hk : Γ ⊢[PRAAx] Grid.scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] Grid.scalarAt grid.multiplier x ≐
      Grid.scalarAt grid.tolerance x*pw (Grid.scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (Grid.scalarAt grid.place x)
      (Grid.scalarAt grid.multiplier x*pw (Grid.scalarAt grid.scale x) (num 12)))
    (hf : Γ ⊢[PRAAx] le (componentMoment grid grid.fpos N x) (componentMoment grid grid.fneg N x+Bf))
    (hg : Γ ⊢[PRAAx] le (componentMoment grid grid.gneg N x) (componentMoment grid grid.gpos N x+Bg))
    (hM : Γ ⊢[PRAAx] le (m*pw (Grid.scalarAt grid.scale x) (Grid.scalarAt grid.order x))
      (centralMass grid N x))
    (bound : Γ ⊢[PRAAx] lt (Bf+Bg+two*Grid.scalarAt grid.growth x*tailMass grid N x)
      (m*Grid.scalarAt grid.scale x)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF grid.paidColumn) N x) (ap2 (sumF grid.targetColumn) N x) := by
  let a := Grid.scalarAt grid.scale x
  let U := Grid.scalarAt grid.multiplier x
  have power : Γ ⊢[PRAAx] le one (pw a b) :=
    le_congr (pw_zero a) (.eqRefl _) (pw_le_pw_exp ha (zero_le b))
  have hUpos := le_congr (.eqRefl _) hU.eqSymm (Common.one_le_mul _ _ hE power)
  exact grid_moment_gap_scaled grid N x b one Bf Bg m ha hUpos hk
    ((Common.mul_one_right U).eqTrans hU) hc hf hg hM
    (lt_congr (.eqRefl _) (congrMul (one_mul m).eqSymm (.eqRefl _)) bound)

/-- Sum the common weight floor over the `S` consecutive rows from `S`
through `2*S-1`. This supplies the central mass used in `grid_moment_gap`
with `m = S*S^(2*k)*W`. -/
theorem central_mass_of_weight_floor (grid : Grid) (N x W : PTm n)
    (hN : Γ ⊢[PRAAx] le (Grid.scalarAt grid.denominator x+Grid.scalarAt grid.denominator x) N)
    (floor : let S := Grid.scalarAt grid.denominator x
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift S) ⟶
        le (Syn.shift W) (inst2 grid.weight (Syn.shift S+var 0) (Syn.shift x)))) :
    let S := Grid.scalarAt grid.denominator x
    let k := Grid.scalarAt grid.order x
    let a := Grid.scalarAt grid.scale x
    Γ ⊢[PRAAx] le (S*pw S (k+k)*W*pw a k) (centralMass grid N x) := by
  intro S k a
  let A := pw a k
  let L := A*pw S (k+k)*W
  let b := centralBody grid
  have weightLower : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift S) ⟶
      le (Syn.shift W) (inst2 grid.weight (Syn.shift S+var 0) (Syn.shift x))) := floor
  have middle : Γ ⊢[PRAAx] le (S*L) (ap2 (sumF (offB b)) S (pairT S x)) := by
    refine uniform_bound_le_sum _ (.allI (.impI ?_))
    let s := Syn.shift S
    let u : PTm (n+1) := s+var 0
    let y := Syn.shift x
    let w := inst2 grid.weight u y
    let Δ := lt (var 0) s :: Γ.map Fm.shift
    have atRow : Δ ⊢[PRAAx] le (Syn.shift W) w := .impE weightLower.allOpen.wk Prf.hyp0
    have lo : Δ ⊢[PRAAx] le s u := le_add_right _ _
    have hi : Δ ⊢[PRAAx] le u (two*s) :=
      le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left s (le_of_lt Prf.hyp0))
    have atCenter := SignedGammaWindowSelection.centralBit_one lo hi
    have powers : Δ ⊢[PRAAx] le (pw s (Syn.shift k+Syn.shift k))
        (pw u (Syn.shift k)*pw s (Syn.shift k)) :=
      le_congr (pw_add s _ _).eqSymm (.eqRefl _) (mul_le_mul_right _ (pw_le_pw _ lo))
    have product := mul_le_mul_left (pw (Syn.shift a) (Syn.shift k))
      (Common.mul_le_mul powers atRow)
    have hL : Syn.shift L = pw (Syn.shift a) (Syn.shift k)*pw s (Syn.shift k+Syn.shift k)*Syn.shift W := by
      simp only [L, A, s, Syn.shift, PTm.subst_mul, subst_ap2, PTm.subst_add]
    rw [show Syn.shift (pairT S x) = pairT s y by simp [s, y, Syn.shift], hL]
    have readback : Δ ⊢[PRAAx] inst2 b u y ≐
        centralBit u s*(pw (Syn.shift a) (Syn.shift k)*kernelWeight u s (Syn.shift k) w) := by
      simp only [b, centralBody, weightedBody, kernelWeight, centralBit, inst2, Grid.scalarAt,
        Syn.shift, s, y, w, S, k, a, PTm.subst_mul, subst_ap2, subst_eqb, PTm.subst_monus,
        Syn.subst_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      exact .eqRefl _
    have eq := (inst2_offB_pair (Γ := Δ) b (var 0) s y).eqTrans
      (readback.eqTrans ((congrMul atCenter (.eqRefl _)).eqTrans (one_mul _)))
    exact le_congr (by ipra_ring) eq.eqSymm product
  let H := monus N (S+S)
  have split := (congrAp2 (sumF b) (eq_add_of_le hN) (.eqRefl x)).eqTrans (sum_split₃ b S S H x)
  have included : Γ ⊢[PRAAx] le (ap2 (sumF (offB b)) S (pairT S x)) (centralMass grid N x) :=
    le_congr (.eqRefl _) split.eqSymm (le_trans (le_add_left _ _) (le_add_right _ _))
  exact le_congr (by unfold L A; ipra_ring) (.eqRefl _) (le_trans middle included)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentBudget
