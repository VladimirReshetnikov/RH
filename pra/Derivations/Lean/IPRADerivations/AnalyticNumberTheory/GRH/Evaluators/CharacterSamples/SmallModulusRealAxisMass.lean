import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRootProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.ReciprocalDivisorClock

/-! The two residue classes in a modulus with units ±1 have
nonnegative dyadic masses. Their difference retains the first
period's quarter-unit margin on the real half-line σ ≥ 1/2. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallModulusRealAxisMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open GaussianCoefficientNameBounds (unit subst_unit)
open ReciprocalDivisorClock (indexed indexed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def program : PTm 6 :=
  rootWeight (var 1) (var 2) (var 3) (var 0*var 4+var 5)

private def data (K a b q r : PTm n) : PTm n := pack ![K,a,b,q,r]

ipra_subst data [subst_pack]

/-- Sum of the integer weight numerators at r, q+r, …, (M−1)q+r. -/
def mass (M K a b q r : PTm n) : PTm n := ap2 (sumF (indexed program)) M (data K a b q r)

ipra_subst mass [subst_ap2,subst_data]

private theorem row (K a b q r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (indexed program) i (data K a b q r) ≐ rootWeight K a b (i*q+r) := by
  have e := indexed_at (Γ := Γ) program i ![K,a,b,q,r]
  have args : (Fin.cases i ![K,a,b,q,r] : Fin 6 → PTm n) = ![i,K,a,b,q,r] := by
    funext j; fin_cases j <;> rfl
  rw [args] at e
  simpa [program,subst_rootWeight,PTm.subst_mul,PTm.subst_add,Syn.subst_var,data,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using e

theorem mass_succ (M K a b q r : PTm n) :
    Γ ⊢[PRAAx] mass (succ M) K a b q r ≐ mass M K a b q r+rootWeight K a b (M*q+r) :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (row _ _ _ _ _ _))

theorem mass_zero (K a b q r : PTm n) : Γ ⊢[PRAAx] mass zero K a b q r ≐ zero :=
  sum_zero _ _

private theorem first_row (K a b q r : PTm n) :
    Γ ⊢[PRAAx] inst2 (indexed program) zero (data K a b q r) ≐ rootWeight K a b r := by
  have e : Γ ⊢[PRAAx] zero*q+r ≐ r := by ipra_ring
  exact (row K a b q r zero).eqTrans (by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight])

/-- Each column sums at most one unit per period. -/
theorem mass_cap (M K a b q r : PTm n) :
    Γ ⊢[PRAAx] le (mass M K a b q r) (M*unit K) := by
  apply sum_le_uniform_bound
  refine .allI (.impI ?_)
  let up (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (up M) :: Γ.map Fm.shift
  have e := row (Γ := Δ) (up K) (up a) (up b) (up q) (up r) i
  have h := le_congr e.eqSymm (.eqRefl _) (rw_le (up K) (up a) (up b) (i*up q+up r))
  simpa only [Δ,i,up,Syn.shift,subst_data,subst_unit,unit,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero] using h

/-- The excess of the identity residue over any residue r≥2 is at
least one quarter of the common denominator at every complete
nonempty period cutoff. -/
theorem quarter_gap (M K a b q r : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hr : Γ ⊢[PRAAx] le two r) :
    Γ ⊢[PRAAx] le (num 4*mass (succ M) K a b q r+unit K) (num 4*mass (succ M) K a b q one) := by
  let f := indexed program
  let x := data K a b q r
  let y := data K a b q one
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (shiftBody f)) M x) (ap2 (sumF (shiftBody f)) M y) := by
    apply sum_le_params
    refine .allI (.impI ?_)
    let up (x : PTm n) := Syn.shift x
    let j : PTm (n+1) := succ (var 0)
    let Δ := lt (var 0) (up M) :: Γ.map Fm.shift
    have h1 : Δ ⊢[PRAAx] le one (up r) := (Order.shift_one_le (le_trans Common.one_le_two hr)).wk
    have h := rw_anti (Γ := Δ) (up K) (up a) (up b) (add_le_add_left (j*up q) h1)
    have compare := le_congr (row (up K) (up a) (up b) (up q) (up r) j).eqSymm
      (row (up K) (up a) (up b) (up q) one j).eqSymm h
    simpa only [Δ,j,x,y,f,up,Syn.shift,subst_data,PTm.subst_succ,PTm.subst_zero,one,inst2_shiftBody] using compare
  have drop := PrincipalRealRootProduct.three_quarters K a b r hb half hr
  have first := (first_row (Γ := Γ) K a b q one).eqTrans (rw_one K a b)
  have other := first_row (Γ := Γ) K a b q r
  have ex := natEq ((sum_shift f M x).eqTrans (congrAdd other (.eqRefl _)))
  have ey := natEq ((sum_shift f M y).eqTrans (congrAdd first (.eqRefl _)))
  change Γ ⊢[PRAAx] le (num 4*ap2 (sumF f) (succ M) x+unit K) (num 4*ap2 (sumF f) (succ M) y)
  ipra_le sl drop + 4*sl tail using
    try ipra_simps
    rw [ex,ey]
    dsimp only [unit]
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallModulusRealAxisMass
