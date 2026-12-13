import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRelativeSample
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SpecializeTactic

/-! After the leading radial value is factored out, a finite signed
half of the derivative tail has a strict, clock-independent norm
budget. Its actual angular row retains independent precision. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRelativeTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFourierPhasePoint (point)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiOrigin (odd)
open TerminalVacuumJacobiSigmaRelativeSample (relativeNumerator observation weighted_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def weighted (p c d k : PTm n) := qmul (point false (odd (succ k)) one) (observation p c d k)

def input (p c d x : PTm n) := pairT (pairT p c) (pairT d x)

def body (f : PTm 2) : PTm 2 :=
  let x := var 1
  qmul (inst2 f (var 0) (sndT (sndT x)))
    (weighted (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (var 0))

def phaseBounds (f : PTm 2) (K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (num 65) (num 64))

namespace LocalSubst
ipra_subst relativeNumerator [TerminalVacuumJacobiOrigin.subst_time]
ipra_subst observation [GaussianPositiveRationalExponentialDecay.inverseData,
  GaussianPositiveRationalExponentialDecay.expData,TerminalVacuumJacobiOrigin.subst_timeDenominator]
ipra_subst weighted [point,TerminalVacuumJacobiOrigin.subst_odd]
end LocalSubst
ipra_subst input
ipra_subst phaseBounds [Syn.subst_shift,Syn.shift_subst]

theorem row_at (f : PTm 2) (p c d x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) k (input p c d x) ≐ qmul (inst2 f k x) (weighted p c d k) := by
  let y := input p c d x
  have front : Γ ⊢[PRAAx] sndT (sndT y) ≐ x := by ipra_pair_simp using [y,input]
  have h₁ : Γ ⊢[PRAAx] fstT (fstT y) ≐ p := by ipra_pair_simp using [y,input]
  have h₂ : Γ ⊢[PRAAx] sndT (fstT y) ≐ c := by ipra_pair_simp using [y,input]
  have h₃ : Γ ⊢[PRAAx] fstT (sndT y) ≐ d := by ipra_pair_simp using [y,input]
  have scalar : Γ ⊢[PRAAx] weighted (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) k ≐ weighted p c d k := by
    ipra_congr (weighted (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [h₁,h₂,h₃,.eqRefl k] using [LocalSubst.subst_weighted]
  have phase : Γ ⊢[PRAAx] inst2 f k (sndT (sndT y)) ≐ inst2 f k x := by
    ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [.eqRefl k,front]
  have read : inst2 (body f) k y = qmul (inst2 f k (sndT (sndT y)))
      (weighted (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) k) := by
    simp only [body,inst2,subst_qmul,LocalSubst.subst_weighted,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Syn.subst_subst]
    refine congrArg₂ qmul (congrArg (fun σ => Syn.subst σ f) ?_) rfl
    funext i
    fin_cases i <;> simp
  rw [show input p c d x = y from rfl, read]
  exact qmul_congr phase scalar

/-- The odd-frequency-weighted relative sample remains geometrically
small after the actual angular observation is applied. -/
theorem row_bound (f : PTm 2) (p c d x k : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c)
    (phase : Γ ⊢[PRAAx] bounded (inst2 f k x) (num 65) (num 64)) :
    Γ ⊢[PRAAx] decay (body f) k (input p c d x) (num 5) := by
  let U := pw (num 8) k
  let V := unit (num 3*k)
  have e : Γ ⊢[PRAAx] V ≐ U :=
    (pw_pow two (num 3) k).eqSymm.eqTrans (congrAp2 powF (.eqRefl k) (pw_numeral 2 3))
  have positive := unit_positive (Γ := Γ) (num 3*k)
  have hU := le_congr (.eqRefl one) e positive
  have hV : Γ ⊢[PRAAx] le one (num 16*V) := positive_product (num 16) V (by ipra_le!) positive
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := by ipra_le!
  have core := bounded_product _ _ _ _ _ _ h64 hV phase (weighted_sample p c d k hd scale)
  have price : Γ ⊢[PRAAx] le ((num 65*num 3)*(num 5*U)) (one*(num 64*(num 16*V))) := by
    ipra_le 49*𝔞 U with -1024*natEq e
  exact bound_congr (row_at f p c d x k).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 hV)
      (positive_product _ _ (by ipra_le!) hU) price core)

/-- Sum any finite signed half of the actual relative derivative
tail. A 65/64 angular observation cap leaves a uniform 8/35 bound. -/
theorem finite_tail (f : PTm 2) (p c d K x : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c)
    (phase : Γ ⊢[PRAAx] phaseBounds f K x) :
    Γ ⊢[PRAAx] bounded (sum (body f) K (input p c d x)) (num 8) (num 7*num 5) := by
  refine sum_bound_on _ _ _ _ (by ipra_le!) ?_
  ipra_enter [hi] with [hd,scale,phase] using [subst_input,subst_phaseBounds,GaussianGeometricSumBounds.subst_decay]
  let sh := fun (a : PTm n) => Syn.shift a
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh K) :: Γ.map Fm.shift
  have choose : Δ ⊢[PRAAx] lt j (sh K) ⟶ bounded (inst2 f j (sh x)) (num 65) (num 64) := by
    simpa only [phaseBounds,Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_bounded,subst_inst2,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,Syn.subst_subst,Syn.inst_succ,PTm.subst_num,sh,Syn.shift,Δ,j] using phase.allE j
  exact row_bound f (sh p) (sh c) (sh d) (sh x) j hd scale (choose.impE hi)

#print axioms row_bound
#print axioms finite_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRelativeTail
