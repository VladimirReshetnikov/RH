import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicMeshPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainMeshFold

/-! Compare literal gain log columns at independent mesh and factorial
clocks. The error is carried by the prime indicator column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLogMesh

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainWeight (column log mask)
open TerminalGainMeshFold (rowBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A log error at most three over V on the integer grid needs the
mesh itself to cover V and the factorial to cover a·mesh·V. -/
theorem integer_log_le (a M M' L L' V : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (clock : Γ ⊢[PRAAx] le V M') (fac : Γ ⊢[PRAAx] le (a*M*V) (fact L))
    (fac' : Γ ⊢[PRAAx] le (a*M'*V) (fact L')) :
    let F := fact L
    let F' := fact L'
    Γ ⊢[PRAAx] le ((V*F')*logNum M F a) ((V*F)*logNum M' F' a+num 3*(F*F')) :=
  HarmonicMeshPower.integer_log_le a M M' L L' V ha hM hM' clock fac fac'

private theorem column_at (M L : PTm 1) (i x : PTm n) :
    inst2 (column M L) i x = log (scalarAt M x) (scalarAt L x) i := by
  simp only [column,inst2,TerminalGainWeight.subst_log,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem mask_at (i x : PTm n) : inst2 mask i x = isP i := by
  simp only [mask,inst2,subst_isP,Syn.subst_var,Matrix.cons_val_zero]

/-- The actual gain columns satisfy the same estimate uniformly over
the entire live prime prefix, including all composite addresses. -/
theorem columns (M L M' L' : PTm 1) (N y V : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt M y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M' y))
    (clock : Γ ⊢[PRAAx] le V (scalarAt M' y))
    (fac : Γ ⊢[PRAAx] le (N*scalarAt M y*V) (fact (scalarAt L y)))
    (fac' : Γ ⊢[PRAAx] le (N*scalarAt M' y*V) (fact (scalarAt L' y))) :
    let F := fact (scalarAt L y)
    let F' := fact (scalarAt L' y)
    Γ ⊢[PRAAx] rowBound (column M L) (column M' L') mask (V*F') (V*F) (num 3*(F*F')) N y := by
  intro F F'
  unfold rowBound
  ipra_enter [inside] with [hM,hM',clock,fac,fac'] using [F,F',fact,subst_ap2,subst_scalarAt]
  let i : PTm (n+1) := var 0
  let y' := Syn.shift y
  rw [column_at,column_at,mask_at]
  ipra_cases (isP_01 i) as [zeroBit,primeBit] with [inside,hM,hM',clock,fac,fac']
  · unfold log
    ipra_rw [zeroBit]
    ipra_le!
  · let m := scalarAt M y'
    let m' := scalarAt M' y'
    let v := Syn.shift V
    have hi : _ ⊢[PRAAx] le i (Syn.shift N) := le_of_lt inside
    have paid := integer_log_le i m m' (scalarAt L y') (scalarAt L' y') v
      (le_trans Common.one_le_two (Valuation.prime_of_isP primeBit).andE₁) hM hM' clock
      (le_trans (mul_le_mul_right v (mul_le_mul_right m hi)) fac)
      (le_trans (mul_le_mul_right v (mul_le_mul_right m' hi)) fac')
    unfold log
    ipra_rw* [primeBit,one_mul,Common.mul_one_right]
    exact paid

#print axioms integer_log_le
#print axioms columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLogMesh
