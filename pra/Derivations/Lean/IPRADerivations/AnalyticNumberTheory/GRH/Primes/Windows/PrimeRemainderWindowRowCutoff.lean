import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment

/-! A row of the original geometric prime window only uses the cutoff
at that row. Its dyadic logarithmic budget is linear in the row index
over the original coarse denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRowCutoff

open_ipra
open PrimeRemainderDecaySchedule (last_cutoff_le_power)
open PrimeRemainderGeometricHinge (lastCutoff packed_denominator_at packed_scale_at packedGrid primeHinge)
open SignedGammaCubicWindowPayment (ceilingQuotient ceiling_quotient_le_iff)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def small (grid : Grid) (x : PTm n) : PTm n :=
  pw (scalarAt grid.denominator x) (pw (scalarAt grid.scale x) (num 3))

def large (grid : Grid) (x : PTm n) : PTm n :=
  pw (succ (scalarAt grid.denominator x)) (pw (scalarAt grid.scale x) (num 3))

def rowCutoff (grid : Grid) (i x : PTm n) : PTm n :=
  quo (pw (large grid x) i) (pw (small grid x) i)

def rowExponent (grid : Grid) (i x : PTm n) : PTm n :=
  ceilingQuotient (pw (scalarAt grid.scale x) (num 3)*i) (scalarAt grid.denominator x)

private theorem terminal_cutoff_at (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    scalarAt (lastCutoff grid horizon) x = rowCutoff grid (scalarAt horizon x) x := by
  simp only [rowCutoff,small,large,lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ]

/-- The cutoff at each original row is positive and monotone up to
the terminal cutoff of that same scan. -/
theorem row_cutoff_bounds (grid : Grid) (horizon : PTm 1) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt horizon x)) :
    Γ ⊢[PRAAx] le one (rowCutoff grid i x) ⋏
      le (rowCutoff grid i x) (scalarAt (lastCutoff grid horizon) x) := by
  let u := large grid x
  let v := small grid x
  let N := scalarAt horizon x
  let j := monus N i
  let r := rowCutoff grid i x
  have hv : Γ ⊢[PRAAx] le one v := pw_one_le hS _
  have bases : Γ ⊢[PRAAx] le v u := pw_le_pw _ (le_succ_self _)
  have hdi : Γ ⊢[PRAAx] pw v i ≐ succ (pred (pw v i)) := Common.pos_of_one_le (pw_one_le hv i)
  have hdN : Γ ⊢[PRAAx] pw v N ≐ succ (pred (pw v N)) := Common.pos_of_one_le (pw_one_le hv N)
  have positive : Γ ⊢[PRAAx] le one r := Division.le_quo_of_mul_le hdi
    (le_congr (Common.mul_one_right (pw v i)).eqSymm (.eqRefl _) (pw_le_pw i bases))
  have cutoff : Γ ⊢[PRAAx] le (pw v i*r) (pw u i) := Division.mul_quo_le hdi
  have endp (a : PTm n) : Γ ⊢[PRAAx] pw a N ≐ pw a i*pw a j :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add a i j)
  have extend : Γ ⊢[PRAAx] le (pw v N*r) (pw u N) :=
    le_congr
      ((congrMul (endp v) (.eqRefl r)).eqTrans (by ipra_ring)).eqSymm
      (endp u).eqSymm (Common.mul_le_mul cutoff (pw_le_pw j bases))
  rw [terminal_cutoff_at]
  exact .andI positive (Division.le_quo_of_mul_le hdN extend)

/-- The exponent pays the actual row cutoff with at most one extra
coarse denominator in the cleared linear rate. -/
theorem row_cutoff_power_budget (grid : Grid) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    let A := pw (scalarAt grid.scale x) (num 3)
    let S := scalarAt grid.denominator x
    let r := rowExponent grid i x
    Γ ⊢[PRAAx] le (rowCutoff grid i x) (pw (num 9) r) ⋏ le (S*r) (S+A*i) := by
  intro A S r
  let g := packedGrid grid
  let s : PTm 1 := fstT (var 0)
  let y := pairT i x
  have hx : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair i x
  have hi : Γ ⊢[PRAAx] scalarAt s y ≐ i := by
    simpa only [s, y, scalarAt, subst_fstT, Syn.subst_var] using (fst_pair (Γ := Γ) i x)
  have hscale : Γ ⊢[PRAAx] scalarAt g.scale y ≐ scalarAt grid.scale x := by
    rw [packed_scale_at]
    exact Prf.eqCongr grid.scale (fun _ => hx)
  have hden : Γ ⊢[PRAAx] scalarAt g.denominator y ≐ S := by
    rw [packed_denominator_at]
    exact Prf.eqCongr grid.denominator (fun _ => hx)
  have hprod : Γ ⊢[PRAAx] le (A*i) (S*r) :=
    (ceiling_quotient_le_iff (A*i) S r hS).iffMp (le_refl r)
  have hpred : Γ ⊢[PRAAx] le (pred S) S :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hS).eqSymm (le_succ_self (pred S))
  have hpay : Γ ⊢[PRAAx] le (S*r) (S+A*i) :=
    le_trans (Division.mul_quo_le (Common.pos_of_one_le hS))
      (le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left (A*i) hpred))
  have hcap := last_cutoff_le_power g s r y (le_congr (.eqRefl _) hden.eqSymm hS)
    (le_congr (congrMul (congrAp2 powF (.eqRefl _) hscale.eqSymm) hi.eqSymm)
      (congrMul hden.eqSymm (.eqRefl r)) hprod)
  rw [terminal_cutoff_at] at hcap
  have hu : Γ ⊢[PRAAx] large g y ≐ large grid x :=
    congrAp2 powF (congrAp2 powF (.eqRefl _) hscale) (congrSucc hden)
  have hv : Γ ⊢[PRAAx] small g y ≐ small grid x :=
    congrAp2 powF (congrAp2 powF (.eqRefl _) hscale) hden
  have read : Γ ⊢[PRAAx] rowCutoff g (scalarAt s y) y ≐ rowCutoff grid i x :=
    congrAp2 quoF (congrAp2 powF hi hu) (congrAp2 powF hi hv)
  exact .andI (le_congr read (.eqRefl _) hcap) hpay

/-- Beyond the cutoff of a row, the subtracted term is larger
than the positive hinge term. -/
theorem row_cutoff_gap (grid : Grid) (i j x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hj : Γ ⊢[PRAAx] lt (rowCutoff grid i x) j) :
    Γ ⊢[PRAAx] le (pw (large grid x) i) (j*pw (small grid x) i) :=
  le_congr (.eqRefl _) (mul_comm _ _) (le_of_lt
    (Division.lt_mul_of_quo_lt (Common.pos_of_one_le (pw_one_le (pw_one_le hS _) i)) hj))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRowCutoff
