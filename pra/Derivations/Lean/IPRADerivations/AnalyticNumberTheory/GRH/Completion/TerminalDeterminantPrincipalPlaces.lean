import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplication

/-! The original finite test follows from primewise principal gains and a residual charge. The full unit row is handled internally at the exact pre-rounding scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open PolynomialBisection (zle_congr zle_scale_cancel)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainRounding (floor floor_bounds subst_floor)
open TerminalGainCopies (copies)
open TerminalGainFold (weighted)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)
open Primes (prime)
open RationalPrimeValuation (value)
open TerminalGainPrice (at_variable)
open private repeat_at shifted from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplication

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalAt (z : SourceData) (R : ZB) (A h r : PTm 1) (p q y : PTm n) :=
  let Z := scalarAt z.baseLogDen y
  principalBound (scalarAt A y) (scalarAt r y) (scalarAt z.lifts y)
    (inst2 (principal z) p y) (Z*Z) (inst2 z.signed.neg p y)
    (fact (scalarAt z.far y)) (scalarAt h y) (value p q) (R.val p y)

def principalPlaces (z : SourceData) (R : ZB) (A h r q N : PTm 1) : Fm PTm 1 := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    principalAt z R A h r (var 0) (Syn.shift q) (var 1))

private theorem correction_at (z : SourceData) (R : ZB) (A r : PTm 1) (p y : PTm n) :
    ZT.toZ Γ ((correction z A r R).val p y) = ZT.toZ Γ
      (ZT.ofNat (scalarAt A y*scalarAt r y*scalarAt z.lifts y*scalarAt z.rank y*
        inst2 (units z) p y)+R.val p y) := by
  have e (c : PTm 1) : inst2 (scalarAt c (var 1)) p y = scalarAt c y := by
    simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  change ZT.toZ Γ ⟨inst2 (addBody (units z*scalarAt (A*r*z.lifts*z.rank) (var 1)) R.pos) p y,
    inst2 (addBody (zero*scalarAt (A*r*z.lifts*z.rank) (var 1)) R.neg) p y⟩ = _
  rw [ZT.toZ_add,ZT.toZ_ofNat,inst2_addBody,inst2_addBody,inst2_mul,inst2_mul,e,inst2_zero]
  simp only [scalarAt,PTm.subst_mul,ZB.val,ZT.toZ,Q.mk_mul,Q.mk_add,Q.mk_zero,map_add,map_mul,map_zero]
  ring

theorem finite_of_principal {Δ : List (Fm PTm 1)} (z : SourceData) (R : ZB) (A h r q N : PTm 1)
    (hz : Δ ⊢[PRAAx] le one z.baseLogDen)
    (cost : Δ ⊢[PRAAx] principalPlaces z R A h r q N) :
    Δ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt z r) (correction z A r R)
      (clearing z A) q (clearing z A) h N N (var 0) := by
  unfold TerminalCorrectedGain.tests
  ipra_enter [hi,hp] with [hz]
  ipra_split
  · refine .impI (Prf.wk ?_)
    let Θ := prime (var 0) :: lt (var 0) (Syn.shift N) :: Δ.map Fm.shift
    have pay := (cost.allOpen.wk.wk.impE hi).impE hp
    have pos : Θ ⊢[PRAAx] le one (scalarAt z.baseLogDen (var 1 : PTm 2)) := by
      rw [shifted]
      exact hz
    have raw := floor_upper z (var 0) (var 1) pos
    have e := add_units _ _ _ _ _ _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ pos pos) raw pay
    have eta : (fun _ : Fin 1 => (var 1 : PTm 2)) = fun i => var i.succ := by
      funext i
      fin_cases i
      rfl
    refine zle_congr ?_ ?_ e
    · simp only [clearing,scalarAt,eta,PTm.subst_mul,fact,subst_ap2,Syn.shift,PTm.subst_zero]
    · unfold copiesAt
      simp only [ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,correction_at,repeat_at,clearing,scalarAt,
        eta,PTm.subst_mul,fact,subst_ap2,PTm.subst_succ,PTm.subst_zero,Q.mk_mul,map_mul]
  · exact .impI (le_lt_absurd _ Prf.hyp0 hi.wk)

#print axioms finite_of_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
