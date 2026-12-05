import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaWindow
import IPRADerivations.Core.Search

/-! Locate a favorable grid row by bounded search on the two cleared moment sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowTest (p m : PTm 2) := monus (succ p) m

/-- First index whose positive column is smaller than its negative column,
or the row count if the scan finds none. -/
def index (p m : PTm 2) (N x : PTm n) := Search.mu (rowTest p m) N x

private theorem test_at (p m : PTm 2) (i x : PTm n) :
    (inst2 (rowTest p m) i x ≐ zero) = lt (inst2 p i x) (inst2 m i x) := by
  simp only [inst2, rowTest, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, lt, le]

/-- A strict gap between the full sums forces the computed index to
lie below the cutoff and to realize a strict gap between the two entries. -/
theorem strict_row_of_sum_lt (p m : PTm 2) (N x : PTm n)
    (gap : Γ ⊢[PRAAx] lt (ap2 (sumF p) N x) (ap2 (sumF m) N x)) :
    let j := index p m N x
    Γ ⊢[PRAAx] lt j N ⋏ lt (inst2 p j x) (inst2 m j x) := by
  intro j
  have spec := Search.search_spec (Γ := Γ) (f := rowTest p m) N j x
  have hit : Γ ⊢[PRAAx] lt j N := by
    refine .orE (lt_or_eq_of_le (Prf.andE₁ spec)) Prf.hyp0 ?_
    have miss : ((j ≐ N) :: Γ) ⊢[PRAAx] j ≐ N := Prf.hyp0
    have rev := sum_le_params (Γ := (j ≐ N) :: Γ) m p x x N (.allI (.impI (by
      let i : PTm (n+1) := var 0
      let y := Syn.shift x
      refine .orE (lt_or_le (inst2 p i y) (inst2 m i y)) ?_ Prf.hyp0
      let Δ := lt (inst2 p i y) (inst2 m i y) :: lt i (Syn.shift N) :: List.map Fm.shift ((j ≐ N) :: Γ)
      have early : Δ ⊢[PRAAx] lt i (Syn.shift j) :=
        lt_congr (.eqRefl i) (Order.shift_eq miss).wk.wk.eqSymm Prf.hyp1
      have early' : Δ ⊢[PRAAx] lt i (Search.mu (rowTest p m) (Syn.shift N) y) := by
        simpa only [j, y, index, Search.mu, Syn.shift, subst_ap2] using early
      have nohit := Search.search_minimal early'
      rw [test_at] at nohit
      exact .botE _ (.impE nohit Prf.hyp0))))
    exact lt_irrefl _ _ (lt_of_lt_of_le gap.wk rev)
  refine .andI hit ?_
  have atHit := Prf.impE (Prf.andE₁ (Prf.andE₂ spec)) hit
  rwa [test_at] at atHit

/-- The indicator for the central interval `[1, 2]` on a grid of denominator `S`. -/
def centralBit (i S : PTm n) : PTm n :=
  eqb (monus S i) zero * eqb (monus i (two*S)) zero

theorem centralBit_one {i S : PTm n} (lo : Γ ⊢[PRAAx] le S i)
    (hi : Γ ⊢[PRAAx] le i (two*S)) : Γ ⊢[PRAAx] centralBit i S ≐ one :=
  (congrMul (eqb_of_eq lo) (eqb_of_eq hi)).eqTrans (one_mul _)

private theorem centralBit_le_one (i S : PTm n) : Γ ⊢[PRAAx] le (centralBit i S) one := by
  have small {a b : PTm n} : Γ ⊢[PRAAx] le (eqb a b) one := by
    refine .orE (eq_or_ne a b) ?_ ?_
    · exact le_congr (eqb_of_eq Prf.hyp0).eqSymm (.eqRefl _) (le_refl one)
    · exact le_congr (eqb_of_ne Prf.hyp0).eqSymm (.eqRefl _) (zero_le one)
  exact le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul small small)

private theorem centralBit_zero {i S : PTm n}
    (outside : Γ ⊢[PRAAx] lt i S ⋎ lt (two*S) i) : Γ ⊢[PRAAx] centralBit i S ≐ zero := by
  refine .orE outside ?_ ?_
  · have h : (lt i S :: Γ) ⊢[PRAAx] neg (le S i) :=
      .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0))
    exact (congrMul (eqb_of_ne h) (.eqRefl _)).eqTrans (zero_mul _)
  · have h : (lt (two*S) i :: Γ) ⊢[PRAAx] neg (le i (two*S)) :=
      .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0))
    exact (congrMul (.eqRefl _) (eqb_of_ne h)).eqTrans (mul_zero _)

open SignedGammaWindow (kernelWeight tailWeight signed_tail_row)

/-- Positive signed moment column with both tails paid. -/
def paidRow (a i S k w C U c fpos gneg : PTm n) : PTm n :=
  (U*fpos+c*gneg)*(pw a k*kernelWeight i S k w)+C*(U+c)*pw a (num 3)*tailWeight i S k w

/-- Negative signed moment column with the requested tolerance on the central interval. -/
def targetRow (a i S k w E U c fneg gpos : PTm n) : PTm n :=
  (U*fneg+c*gpos+E*centralBit i S)*(pw a k*kernelWeight i S k w)

/-- A row where the target wins locates the favorable cutoff `a^3*i/S` in
`[a^2,a^4]`, with signed difference at most the tolerance `E`.
The conclusion gives the interval bounds with denominator `S` cleared. -/
theorem favorable_cutoff_of_row (a i S k w C E U c fpos fneg gpos gneg : PTm n)
    (ha : Γ ⊢[PRAAx] le two a)
    (hf : Γ ⊢[PRAAx] le fneg (fpos+C*(S+pw a (num 3)*i)))
    (hg : Γ ⊢[PRAAx] le gpos (gneg+C*(S+pw a (num 3)*i)))
    (gap : Γ ⊢[PRAAx] lt (paidRow a i S k w C U c fpos gneg)
      (targetRow a i S k w E U c fneg gpos)) :
    Γ ⊢[PRAAx] (le (pw a (num 2)*S) (pw a (num 3)*i) ⋏
      le (pw a (num 3)*i) (pw a (num 4)*S)) ⋏ le (U*fpos+c*gneg) (U*fneg+c*gpos+E) := by
  let K := pw a k*kernelWeight i S k w
  let P := U*fpos+c*gneg
  let M := U*fneg+c*gpos
  let charge := C*(U+c)*pw a (num 3)*tailWeight i S k w
  let target := targetRow a i S k w E U c fneg gpos
  let paid := paidRow a i S k w C U c fpos gneg
  change Γ ⊢[PRAAx] lt paid target at gap
  have ha₁ : Γ ⊢[PRAAx] le one a := le_trans (le_succ_self one) ha
  have impossible : Γ ⊢[PRAAx]
      (le (a*i) S ⋎ le (a*S) i) ⟶ (centralBit i S ≐ zero) ⟶ Fm.bot := by
    refine .impI (.impI ?_)
    have tail := signed_tail_row (Γ := (centralBit i S ≐ zero) :: (le (a*i) S ⋎ le (a*S) i) :: Γ) a i S k w C U c fpos fneg gpos gneg
      ha₁.wk.wk Prf.hyp1 hf.wk.wk hg.wk.wk
    have bare : ((centralBit i S ≐ zero) :: (le (a*i) S ⋎ le (a*S) i) :: Γ) ⊢[PRAAx]
        target ≐ M*K := by
      unfold target targetRow M K
      ipra_lc 𝔞 E * 𝔞 (pw a k*kernelWeight i S k w) * natEq Prf.hyp0
    exact lt_irrefl _ _ (lt_of_lt_of_le gap.wk.wk (le_congr bare.eqSymm (.eqRefl _) tail))
  have lo : Γ ⊢[PRAAx] le S (a*i) := by
    refine .orE (lt_or_le (a*i) S) ?_ Prf.hyp0
    have step : (lt (a*i) S :: Γ) ⊢[PRAAx] le i (a*i) :=
      le_congr (one_mul i) (.eqRefl _) (mul_le_mul_right i ha₁.wk)
    exact .botE _ (.impE (.impE impossible.wk (.orI₁ (le_of_lt Prf.hyp0)))
      (centralBit_zero (.orI₁ (lt_of_le_of_lt step Prf.hyp0))))
  have hi : Γ ⊢[PRAAx] le i (a*S) := by
    refine .orE (lt_or_le (a*S) i) ?_ Prf.hyp0
    have step : (lt (a*S) i :: Γ) ⊢[PRAAx] le (two*S) (a*S) := mul_le_mul_right S ha.wk
    exact .botE _ (.impE (.impE impossible.wk (.orI₂ (le_of_lt Prf.hyp0)))
      (centralBit_zero (.orI₂ (lt_of_le_of_lt step Prf.hyp0))))
  refine .andI (.andI ?_ ?_) ?_
  · have cubic : Γ ⊢[PRAAx] pw a (num 2)*a ≐ pw a (num 3) :=
      (pw_succ a (num 2)).eqSymm
    exact le_congr (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul cubic (.eqRefl i)))
      (mul_le_mul_left (pw a (num 2)) lo)
  · have quartic : Γ ⊢[PRAAx] pw a (num 3)*a ≐ pw a (num 4) :=
      (pw_succ a (num 3)).eqSymm
    exact le_congr (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul quartic (.eqRefl S)))
      (mul_le_mul_left (pw a (num 3)) hi)
  · refine .orE (lt_or_le (M+E) P) ?_ Prf.hyp0
    have extra := mul_le_mul_left E (centralBit_le_one (Γ := lt (M+E) P :: Γ) i S)
    have bound : (lt (M+E) P :: Γ) ⊢[PRAAx] le target (P*K) := by
      have tol : (lt (M+E) P :: Γ) ⊢[PRAAx] le (M+E*centralBit i S) (M+E) :=
        le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left M extra)
      exact mul_le_mul_right K (le_trans tol (le_of_lt Prf.hyp0))
    have rev : (lt (M+E) P :: Γ) ⊢[PRAAx] le target paid :=
      le_trans bound (le_add_right (P*K) charge)
    exact lt_irrefl _ _ (lt_of_lt_of_le gap.wk rev)

/-- A rational grid and two signed sample tables at a common denominator.
The seven scalar terms read the packed parameter. The other terms read
the row index and the same parameter. -/
structure Grid where
  scale : PTm 1
  denominator : PTm 1
  order : PTm 1
  growth : PTm 1
  tolerance : PTm 1
  multiplier : PTm 1
  place : PTm 1
  weight : PTm 2
  fpos : PTm 2
  fneg : PTm 2
  gpos : PTm 2
  gneg : PTm 2

namespace Grid

/-- Evaluate a scalar body at the parameter common to all grid rows. -/
def scalarAt (t : PTm 1) (x : PTm n) := Syn.subst (fun _ => x) t

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (t : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt t x) = scalarAt t (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- The positive column and the allowance for the two tails. -/
def paidColumn (grid : Grid) : PTm 2 :=
  paidRow (scalarAt grid.scale (var 1)) (var 0) (scalarAt grid.denominator (var 1))
    (scalarAt grid.order (var 1)) grid.weight (scalarAt grid.growth (var 1))
    (scalarAt grid.multiplier (var 1)) (scalarAt grid.place (var 1)) grid.fpos grid.gneg

/-- The negative column with the tolerance on the central interval. -/
def targetColumn (grid : Grid) : PTm 2 :=
  targetRow (scalarAt grid.scale (var 1)) (var 0) (scalarAt grid.denominator (var 1))
    (scalarAt grid.order (var 1)) grid.weight (scalarAt grid.tolerance (var 1))
    (scalarAt grid.multiplier (var 1)) (scalarAt grid.place (var 1)) grid.fneg grid.gpos

/-- The directional growth bounds needed for `U*f - c*g` at row `i`. -/
def growthAt (grid : Grid) (i x : PTm n) : Fm PTm n :=
  let bound := scalarAt grid.growth x * (scalarAt grid.denominator x + pw (scalarAt grid.scale x) (num 3)*i)
  le (inst2 grid.fneg i x) (inst2 grid.fpos i x+bound) ⋏
    le (inst2 grid.gpos i x) (inst2 grid.gneg i x+bound)

private theorem subst_growthAt {m : ℕ} (σ : Fin n → PTm m) (grid : Grid) (i x : PTm n) :
    (grid.growthAt i x).subst σ = grid.growthAt (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [growthAt, Fm.subst_and, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2,
    PTm.subst_num, subst_scalarAt, subst_inst2]

/-- The row selected from the finite gamma moment inequality. -/
def favorableIndex (grid : Grid) (N x : PTm n) : PTm n :=
  index grid.paidColumn grid.targetColumn N x

/-- The finite signed gamma moment inequality supplies a computed cutoff
in the far window with the prescribed signed tolerance. -/
theorem favorable_cutoff_of_moment_gap (grid : Grid) (N x : PTm n)
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (growth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ grid.growthAt (var 0) (Syn.shift x)))
    (gap : Γ ⊢[PRAAx] lt (ap2 (sumF grid.paidColumn) N x) (ap2 (sumF grid.targetColumn) N x)) :
    let j := grid.favorableIndex N x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let U := scalarAt grid.multiplier x
    let c := scalarAt grid.place x
    let W := pw a (num 3)*j
    Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏
      ((le (pw a (num 2)*S) W ⋏ le W (pw a (num 4)*S)) ⋏
        le (U*inst2 grid.fpos j x+c*inst2 grid.gneg j x)
          (U*inst2 grid.fneg j x+c*inst2 grid.gpos j x+scalarAt grid.tolerance x))) := by
  intro j a S U c W
  have witness := strict_row_of_sum_lt grid.paidColumn grid.targetColumn N x gap
  have hj : Γ ⊢[PRAAx] lt j N := .andE₁ witness
  have atJ := growth.allE j
  simp only [Fm.subst_imp, subst_lt, subst_growthAt, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at atJ
  have est := Prf.impE atJ hj
  have hrow := Prf.andE₂ witness
  change Γ ⊢[PRAAx] lt (inst2 grid.paidColumn j x) (inst2 grid.targetColumn j x) at hrow
  simp only [Grid.paidColumn, Grid.targetColumn, paidRow, targetRow, centralBit,
    kernelWeight, tailWeight, inst2, subst_scalarAt, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, subst_eqb, PTm.subst_num, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hrow
  refine .andI hj (.andI hS ?_)
  exact favorable_cutoff_of_row a j S (scalarAt grid.order x)
    (inst2 grid.weight j x) (scalarAt grid.growth x) (scalarAt grid.tolerance x) U c
    (inst2 grid.fpos j x) (inst2 grid.fneg j x) (inst2 grid.gpos j x) (inst2 grid.gneg j x)
    ha (.andE₁ est) (.andE₂ est) hrow

end Grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection
