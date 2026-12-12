import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanMobius

/-! Read each transposed divisor column of the original finite trace
as a single cycle with its exact constant Möbius coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanColumn

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (subst_data)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product natScale_congr natScale_zero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open JacobiCoprimeMobius (coefficient subst_coefficient divisor_at)
open TerminalVacuumRamanujanMobius (matrix matrix_at term)
open TerminalVacuumRamanujanCycle (divisorCycle masked_cycle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cell (f : PTm 2) (p P k d j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j P) :
    let w := coefficient f P d
    let b := CharacterAdditiveCycleCancellation.body
    let x := CharacterAdditiveCycleCancellation.data p P k
    let y := GaussianRationalMultiplesRange.data d P x
    Γ ⊢[PRAAx] inst3 (matrix f) j d (TerminalVacuumRamanujanMobius.data p P k) ≐
      qmul (naturalPoint w) (inst2 (GaussianRationalMultiplesRange.maskedBody b) j y) := by
  intro w b x y
  let v := TerminalVacuumRamanujanMobius.sample p P k j
  have start := (matrix_at (Γ := Γ) f p P k j d).eqTrans (natScale_congr (divisor_at f P (succ j) d) (.eqRefl v))
  refine start.eqTrans ?_
  refine .orE (eq_or_ne (rem (succ j) d) zero) ?_ ?_
  · have divisible : (dvd d (succ j)) :: Γ ⊢[PRAAx] dvd d (succ j) := Prf.hyp0
    have active := GaussianRationalMultiplesRange.masked_at_multiple b d P x j hd.wk hj.wk divisible
    have read := active.eqTrans (TerminalVacuumRamanujanCycle.cycle_row_at p P k (succ j))
    have weight := (congrMul (.eqRefl w) (eqb_of_eq divisible)).eqTrans (Common.mul_one_right w)
    exact (natScale_congr weight (.eqRefl v)).eqTrans
      ((natScale_as_product w v).eqTrans (qmul_congr (.eqRefl _) read.eqSymm))
  · have misses : neg (dvd d (succ j)) :: Γ ⊢[PRAAx] neg (dvd d (succ j)) := Prf.hyp0
    have inactive := GaussianRationalMultiplesRange.masked_at_nonmultiple b d P x j hd.wk misses
    have weight := (congrMul (.eqRefl w) (eqb_of_ne misses)).eqTrans (mul_zero w)
    exact (natScale_congr weight (.eqRefl v)).eqTrans ((natScale_zero v).eqTrans
      ((qmul_congr (.eqRefl _) inactive).eqTrans (qmul_zero_right _)).eqSymm)

/-- The transposed column at a divisor retains the exact original
Möbius coefficient, outside the corresponding complete root cycle. -/
theorem active (f : PTm 2) (p P k d : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (divides : Γ ⊢[PRAAx] rem P d ≐ zero) :
    Γ ⊢[PRAAx] column (matrix f) d P (TerminalVacuumRamanujanMobius.data p P k) ≐
      natScale (coefficient f P d) (divisorCycle p P (quo P d) d k) := by
  let x := CharacterAdditiveCycleCancellation.data p P k
  let y := GaussianRationalMultiplesRange.data d P x
  let w := coefficient f P d
  let b := GaussianRationalMultiplesRange.maskedBody CharacterAdditiveCycleCancellation.body
  have masked := masked_cycle p P d k hP hd divides
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl (naturalPoint w)) masked).eqTrans (natScale_as_product w _).eqSymm)
  show Γ ⊢[PRAAx] column (matrix f) d P (TerminalVacuumRamanujanMobius.data p P k) ≐
    qmul (naturalPoint w) (sum b P y)
  ipra_qsum_congr [hj] with [hd] using [w,x,y,b,subst_coefficient,subst_data,
    TerminalVacuumRamanujanMobius.subst_data,GaussianRationalMultiplesRange.subst_data]
  exact cell f (Syn.shift p) (Syn.shift P) (Syn.shift k) (Syn.shift d) (var 0) hd hj

/-- A zero coefficient removes the entire divisor column. This covers
nondivisors and the zero index without any phase estimate. -/
theorem zero_column (f : PTm 2) (p P k d : PTm n)
    (hz : Γ ⊢[PRAAx] coefficient f P d ≐ zero) :
    Γ ⊢[PRAAx] column (matrix f) d P (TerminalVacuumRamanujanMobius.data p P k) ≐ qzero := by
  ipra_qsum_zero [_hj] with [hz] using [TerminalVacuumRamanujanMobius.subst_data,subst_coefficient]
  let S (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  let Δ := lt j (S P) :: Γ.map Fm.shift
  let v := TerminalVacuumRamanujanMobius.sample (S p) (S P) (S k) j
  have read := matrix_at (Γ := Δ) f (S p) (S P) (S k) j (S d)
  have weight := (divisor_at f (S P) (succ j) (S d)).eqTrans
    ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _))
  exact read.eqTrans ((natScale_congr weight (.eqRefl v)).eqTrans (natScale_zero v))

#print axioms active
#print axioms zero_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanColumn
