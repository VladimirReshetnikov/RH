import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResidueWeightGap
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallModulusRealAxisMass

/-! Accumulate the first-period gain and the integer rounding errors over
the four residue columns of an original complete-period Dirichlet prefix. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueAxisMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open SmallModulusRealAxisMass (mass subst_mass mass_zero mass_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gap (M K a b q h y : PTm n) : Fm PTm n :=
  let m := mass (succ M) K a b q
  le (num 32*(m (one+h)+m y)+unit K) (num 32*(m one+m (y+h)+two*succ M))

ipra_subst gap [subst_mass,subst_unit]

private theorem aligned (K a b x y : PTm n) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] rootWeight K a b x ≐ rootWeight K a b y := by
  ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl K,.eqRefl a,.eqRefl b,e] using [subst_rootWeight]

private theorem initial (K a b q h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hh : Γ ⊢[PRAAx] le one h) (hy : Γ ⊢[PRAAx] le two y) :
    Γ ⊢[PRAAx] gap zero K a b q h y := by
  have first (r : PTm n) : Γ ⊢[PRAAx] mass (succ zero) K a b q r ≐ rootWeight K a b r :=
    (mass_succ zero K a b q r).eqTrans ((congrAdd (mass_zero K a b q r)
      (aligned K a b _ r (by ipra_ring))).eqTrans (zero_add _))
  have u := natEq ((first one).eqTrans (rw_one K a b))
  have x := natEq (first (one+h))
  have z := natEq (first y)
  have w := natEq (first (y+h))
  have g := FourResidueWeightGap.first_gap K a b h y hb half hh hy
  dsimp only [gap]
  ipra_le sl g using
    try ipra_simps
    rw [u,x,z,w]
    dsimp only [unit]
    ring

private theorem advance (M K a b q h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hy : Γ ⊢[PRAAx] le two y) (previous : Γ ⊢[PRAAx] gap M K a b q h y) :
    Γ ⊢[PRAAx] gap (succ M) K a b q h y := by
  let A := succ M*q
  have g := FourResidueWeightGap.two_units K a b (A+one) h (A+y) hb (le_add_left one A)
    (add_le_add_left A (le_trans Common.one_le_two hy))
  have align (r : PTm n) := natEq (aligned (Γ := Γ) K a b (A+(r+h)) ((A+r)+h) (by ipra_ring))
  have step (r : PTm n) := natEq (mass_succ (Γ := Γ) (succ M) K a b q r)
  dsimp only [gap] at previous ⊢
  ipra_le sl previous + 32*sl g using
    try ipra_simps
    rw [step (one+h),step y,step one,step (y+h)]
    dsimp only [A] at *
    rw [align one,align y]
    ring

private def ordered (M K a b q r t : PTm n) : Fm PTm n :=
  le (mass M K a b q t) (mass M K a b q r)

ipra_subst ordered [subst_mass]

/-- Each complete residue-column mass decreases with the residue
index at the same cutoff and weight precision. -/
theorem column_order (M K a b q r t : PTm n) (ht : Γ ⊢[PRAAx] le r t) :
    Γ ⊢[PRAAx] le (mass M K a b q t) (mass M K a b q r) := by
  let up (z : PTm n) := Syn.shift z
  have step {k : ℕ} {Θ : List (Fm PTm k)} (j K a b q r t : PTm k)
      (cmp : Θ ⊢[PRAAx] le r t) (ih : Θ ⊢[PRAAx] ordered j K a b q r t) :
      Θ ⊢[PRAAx] ordered (succ j) K a b q r t := by
    have row := rw_anti K a b (add_le_add_left (j*q) cmp)
    exact le_congr (mass_succ j K a b q t).eqSymm (mass_succ j K a b q r).eqSymm (add_le_add₂ ih row)
  have all : Γ ⊢[PRAAx] .all (ordered (var 0) (up K) (up a) (up b) (up q) (up r) (up t)) := by
    ipra_qfind [up,subst_ordered]
    · exact le_congr (mass_zero K a b q t).eqSymm (mass_zero K a b q r).eqSymm (le_refl zero)
    · exact step _ _ _ _ _ _ _ (Order.shift_le ht).wk Prf.hyp0
  change Γ ⊢[PRAAx] ordered M K a b q r t
  simpa only [up,subst_ordered,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE M

/-- The outer two columns of every nonempty complete prefix retain the
first period's reserve, with precisely two rounding units per period. -/
theorem complete_gap (M K a b q h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hh : Γ ⊢[PRAAx] le one h) (hy : Γ ⊢[PRAAx] le two y) :
    let m := mass (succ M) K a b q
    Γ ⊢[PRAAx] le (num 32*(m (one+h)+m y)+unit K) (num 32*(m one+m (y+h)+two*succ M)) := by
  let up (z : PTm n) := Syn.shift z
  have all : Γ ⊢[PRAAx] .all (gap (var 0) (up K) (up a) (up b) (up q) (up h) (up y)) := by
    ipra_qfind [up,subst_gap]
    · exact initial K a b q h y hb half hh hy
    · have hy' : Γ.map Fm.shift ⊢[PRAAx] le two (up y) := by
        simpa only [up,Syn.shift,two,one,PTm.subst_succ,PTm.subst_zero] using Order.shift_le hy
      exact advance _ _ _ _ _ _ _ (Order.shift_one_le hb).wk hy'.wk Prf.hyp0
  change Γ ⊢[PRAAx] gap M K a b q h y
  simpa only [up,subst_gap,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE M

/-- If the chosen weight clock pays 128 numerator units per period,
the accumulated scalar gap is at least one sixty-fourth. -/
theorem paid_gap (M K a b q h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hh : Γ ⊢[PRAAx] le one h) (hy : Γ ⊢[PRAAx] le two y)
    (paid : Γ ⊢[PRAAx] le (num 128*succ M) (unit K)) :
    let m := mass (succ M) K a b q
    Γ ⊢[PRAAx] le (num 64*(m (one+h)+m y)+unit K) (num 64*(m one+m (y+h))) := by
  have g := complete_gap M K a b q h y hb half hh hy
  ipra_le 2*sl g + sl paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueAxisMass
