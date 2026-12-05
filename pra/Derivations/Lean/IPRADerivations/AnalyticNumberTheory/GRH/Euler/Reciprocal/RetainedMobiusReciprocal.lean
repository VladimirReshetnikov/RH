import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.ReciprocalDivisorClock
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerWeightedProduct

/-! # Möbius cancellation for an actual retained character at a rational point -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample sampleCost subst_primeSample)
open GaussianMobiusReciprocal (convolution productsClose)
open ReciprocalDivisorClock (indexed clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sampleProgram : PTm 11 :=
  primeSample (var 1) (var 2) (var 3) (var 4) (var 5) (var 0) (var 6) (var 7) (var 8) (var 9) (var 10)

def row : PTm 2 := indexed sampleProgram

def data (q r c K p a b u v den : PTm n) : PTm n :=
  pack ![q,r,c,K,p,a,b,u,v,den]

ipra_subst data [subst_pack]

theorem row_at (q r c K p a b u v den j : PTm n) :
    Γ ⊢[PRAAx] inst2 row j (data q r c K p a b u v den) ≐ primeSample q r c K p j a b u v den := by
  have e := ReciprocalDivisorClock.indexed_at (Γ := Γ) sampleProgram j ![q,r,c,K,p,a,b,u,v,den]
  have args : (Fin.cases j ![q,r,c,K,p,a,b,u,v,den] : Fin 11 → PTm n) = ![j,q,r,c,K,p,a,b,u,v,den] := by
    funext i; fin_cases i <;> rfl
  rw [args] at e
  simpa [row,data,sampleProgram,subst_primeSample,Syn.subst_var] using e

private theorem product_at (q r c K p m a b u v den d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (count q)) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] le (clock p m a b u v den) K)
    (hd : Γ ⊢[PRAAx] lt d (succ m)) (pos : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (divides : Γ ⊢[PRAAx] rem m d ≐ zero) :
    let x := data q r c K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (qmul (inst2 row d x) (inst2 row (quo m d) x))
      (inst2 row m x) sampleCost (unit p) := by
  have hpos := Common.one_le_of_pos pos
  have hdle := dvd_le' pos divides (Common.pos_of_one_le hm)
  have hM := BlockCross.one_le_quo hpos hdle
  have h := RetainedEulerWeightedProduct.dirichlet_product q r c K p d (quo m d) a b u v den
    (Common.pos_of_one_le hq) hr hpos hM hb hden hc (le_trans (ReciprocalDivisorClock.row_paid _ _ _ _ _ _ _ _ hd) hK)
  let A (z : PTm n) := primeSample q r c K p z a b u v den
  have product : Γ ⊢[PRAAx] A (d*quo m d) ≐ A m := by
    ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11) with
      [.eqRefl q,.eqRefl r,.eqRefl c,.eqRefl K,.eqRefl p,(eq_of_dvd' pos divides).eqSymm,
       .eqRefl a,.eqRefl b,.eqRefl u,.eqRefl v,.eqRefl den]
  have read (j : PTm n) : Γ ⊢[PRAAx] inst2 row j (data q r c K p a b u v den) ≐ A j :=
    row_at _ _ _ _ _ _ _ _ _ _ _
  exact distance_congr (qmul_congr (read d).eqSymm (read (quo m d)).eqSymm)
    (product.eqTrans (read m).eqSymm) (.eqRefl _) (.eqRefl _) h

theorem products_close (q r c K p m a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (count q)) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hK : Γ ⊢[PRAAx] le (clock p m a b u v den) K) :
    Γ ⊢[PRAAx] productsClose row (data q r c K p a b u v den) m (succ m) sampleCost (unit p) := by
  refine .allI (.impI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let d : PTm (n+1) := var 0
  let Δ := ((d ≐ succ (pred d)) ⋏ (rem (sh m) d ≐ zero)) :: lt d (succ (sh m)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (sh r) (count (sh q)) := by
    simpa only [sh,Syn.shift,GeneratedExponentTables.subst_count] using (Order.shift_lt hr).wk.wk
  have phase : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor] using hc.shift.wk.wk
  have clockPaid : Δ ⊢[PRAAx] le (clock (sh p) (sh m) (sh a) (sh b) (sh u) (sh v) (sh den)) (sh K) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_le,ReciprocalDivisorClock.subst_clock] using hK.shift.wk.wk
  have result := product_at (sh q) (sh r) (sh c) (sh K) (sh p) (sh m) (sh a) (sh b) (sh u) (sh v) (sh den) d
    (Order.shift_one_le hq).wk.wk live (Order.shift_one_le hm).wk.wk
    (Order.shift_one_le hb).wk.wk (Order.shift_one_le hden).wk.wk phase clockPaid (Prf.hyp1 : Δ ⊢[PRAAx] _)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂
  simpa only [d,sh,Syn.shift,PTm.subst_succ,subst_data,ChangedLevelPrimeFactor.subst_sampleCost,GaussianCoefficientNameBounds.subst_unit] using result

/-- The two finite divisor sums on the same retained row differ by its
Dirichlet unit coefficient, up to the explicit sampled product error. -/
theorem coefficient_estimate (q r c K p m a b u v den B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (count q)) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le (succ m) B)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hK : Γ ⊢[PRAAx] le (clock p m a b u v den) K) :
    let J := succ m
    let x := data q r c K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (convolution true row x B m J)
      (qadd (convolution false row x B m J) (qmul (primeSample q r c K p m a b u v den) (radiusPoint (eqb m one) one)))
      (J*sampleCost+J*sampleCost) (unit p) := by
  have near := GaussianMobiusReciprocal.coefficient_estimate row (data q r c K p a b u v den) B m (succ m) sampleCost
    (unit p) hm hB (le_refl _) (unit_positive _) (products_close _ _ _ _ _ _ _ _ _ _ _ hq hr hm hb hden hc hK)
  exact distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
    (qmul_congr (row_at q r c K p a b u v den m) (.eqRefl _))) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusReciprocal
