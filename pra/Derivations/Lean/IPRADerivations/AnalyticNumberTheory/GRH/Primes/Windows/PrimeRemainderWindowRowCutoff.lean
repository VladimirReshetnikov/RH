import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment

/-! A row of the original geometric prime window only uses the cutoff
at that row. Its dyadic logarithmic budget is linear in the row index
over the original coarse denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRowCutoff

open_ipra
open LeanProofs.IPRA.Analysis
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

/-- A row at physical coordinate at least r has a literal integer
cutoff of at least 2^r. -/
theorem row_cutoff_dyadic_lower (grid : Grid) (i r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hReach : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*r) (pw (scalarAt grid.scale x) (num 3)*i)) :
    Γ ⊢[PRAAx] le (GaussianCoefficientNameBounds.unit r) (rowCutoff grid i x) := by
  let g := packedGrid grid
  let s : PTm 1 := fstT (var 0)
  let y := pairT i x
  have hx : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair i x
  have hi : Γ ⊢[PRAAx] scalarAt s y ≐ i := by
    simpa only [s,y,scalarAt,subst_fstT,Syn.subst_var] using (fst_pair (Γ := Γ) i x)
  have hscale : Γ ⊢[PRAAx] scalarAt g.scale y ≐ scalarAt grid.scale x := by
    rw [packed_scale_at]
    exact Prf.eqCongr grid.scale (fun _ => hx)
  have hden : Γ ⊢[PRAAx] scalarAt g.denominator y ≐ scalarAt grid.denominator x := by
    rw [packed_denominator_at]
    exact Prf.eqCongr grid.denominator (fun _ => hx)
  have cap := PrimeRemainderDecaySchedule.last_cutoff_ge_dyadic g s r y (le_congr (.eqRefl _) hden.eqSymm hS)
    (le_congr (congrMul hden.eqSymm (.eqRefl r))
      (congrMul (congrAp2 powF (.eqRefl _) hscale.eqSymm) hi.eqSymm) hReach)
  rw [terminal_cutoff_at] at cap
  have hu : Γ ⊢[PRAAx] large g y ≐ large grid x :=
    congrAp2 powF (congrAp2 powF (.eqRefl _) hscale) (congrSucc hden)
  have hv : Γ ⊢[PRAAx] small g y ≐ small grid x :=
    congrAp2 powF (congrAp2 powF (.eqRefl _) hscale) hden
  exact le_congr (.eqRefl _)
    (congrAp2 quoF (congrAp2 powF hi hu) (congrAp2 powF hi hv)) cap

/-- The difference between the rational and integer smoothed kernels
is exactly the fractional cutoff remainder times the prime index. -/
theorem cutoff_kernel_floor (B H j : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hj : Γ ⊢[PRAAx] le j (quo B H)) :
    let n := quo B H
    let r := rem B H
    let k := monus n j
    let g := monus B (j*H)
    Γ ⊢[PRAAx] (n*g ≐ B*k+j*r) ⋏ le (B*k) (n*g) ⋏ le (n*g) (B*(k+one)) := by
  intro n r k g
  have div := div_mod_at (x := B) (Common.pos_of_one_le hH)
  have split : Γ ⊢[PRAAx] n ≐ j+k := eq_add_of_le hj
  have numerator : Γ ⊢[PRAAx] B ≐ j*H+(H*k+r) :=
    div.andE₁.eqTrans
      ((congrAdd (congrMul (.eqRefl H) split) (.eqRefl r)).eqTrans (by ipra_ring))
  have gap : Γ ⊢[PRAAx] g ≐ H*k+r := Common.monus_of_eq numerator
  have exactRead : Γ ⊢[PRAAx] n*g ≐ B*k+j*r := by
    refine (congrMul (.eqRefl n) gap).eqTrans ?_
    have expand : Γ ⊢[PRAAx] n*(H*k+r) ≐ (H*n)*k+n*r := by ipra_ring
    have collect : Γ ⊢[PRAAx] (H*n)*k+(j+k)*r ≐ (H*n+r)*k+j*r := by ipra_ring
    exact expand.eqTrans ((congrAdd (.eqRefl _) (congrMul split (.eqRefl _))).eqTrans
      (collect.eqTrans (congrAdd (congrMul div.andE₁.eqSymm (.eqRefl k)) (.eqRefl _))))
  have carry : Γ ⊢[PRAAx] le (j*r) B :=
    le_trans (Common.mul_le_mul hj (le_of_lt div.andE₂))
      (le_congr (mul_comm H n) (.eqRefl _) (Division.mul_quo_le (Common.pos_of_one_le hH)))
  have lower : Γ ⊢[PRAAx] le (B*k) (n*g) :=
    le_congr (.eqRefl _) exactRead.eqSymm (le_add_right _ _)
  have upper : Γ ⊢[PRAAx] le (n*g) (B*(k+one)) :=
    le_congr exactRead.eqSymm (by ipra_ring) (add_le_add_left (B*k) carry)
  exact .andI exactRead (.andI lower upper)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRowCutoff
