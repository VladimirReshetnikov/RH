import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolutionClock

/-! A common clock for the positive divisor pairs at any rational real
part. The sum runs over the same indices as the Möbius convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReciprocalDivisorClock

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open ChangedLevelPrimeFactor (rowClock subst_rowClock)

variable {n r : ℕ} {Γ : List (Fm PTm n)}

/-- Store the fixed fields of an indexed row program in the second argument. -/
def indexed (f : PTm (r+1)) : PTm 2 :=
  Syn.subst (Fin.cases (var 0) (fun i => at1 (projections r i) (var 1))) f

theorem indexed_at (f : PTm (r+1)) (d : PTm n) (xs : Fin r → PTm n) :
    Γ ⊢[PRAAx] inst2 (indexed f) d (pack xs) ≐ Syn.subst (Fin.cases d xs) f := by
  simp only [inst2,indexed,Syn.subst_subst]
  apply Prf.eqCongr
  intro j
  cases j using Fin.cases with
  | zero => exact .eqRefl _
  | succ j => simpa only [Fin.cases_succ,at1_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
      (projections_pack (Γ := Γ) xs j)

private def program : PTm 8 :=
  rowClock (var 1) (var 0) (quo (var 2) (var 0)) (var 3) (var 4) (var 5) (var 6) (var 7)

private def data (p m a b tp tn den : PTm n) : PTm n := pack ![p,m,a,b,tp,tn,den]

ipra_subst data [subst_pack]

def clock (p m a b tp tn den : PTm n) : PTm n :=
  ap2 (sumF (indexed program)) (succ m) (data p m a b tp tn den)

ipra_subst clock [subst_data,subst_ap2,PTm.subst_succ]

theorem row_paid (p m a b tp tn den d : PTm n) (hd : Γ ⊢[PRAAx] lt d (succ m)) :
    Γ ⊢[PRAAx] le (rowClock p d (quo m d) a b tp tn den) (clock p m a b tp tn den) := by
  have e := indexed_at (Γ := Γ) program d ![p,m,a,b,tp,tn,den]
  have args : (Fin.cases d ![p,m,a,b,tp,tn,den] : Fin 8 → PTm n) = ![d,p,m,a,b,tp,tn,den] := by
    funext i; fin_cases i <;> rfl
  rw [args] at e
  have atRow : Γ ⊢[PRAAx] inst2 (indexed program) d (data p m a b tp tn den) ≐
      rowClock p d (quo m d) a b tp tn den := by
    simpa [program,subst_rowClock,subst_ap2,Syn.subst_var,Fin.cases_zero,Fin.cases_succ,
      data,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using e
  exact le_congr atRow (.eqRefl _) (sum_term_le (indexed program) (x := data p m a b tp tn den) hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReciprocalDivisorClock
