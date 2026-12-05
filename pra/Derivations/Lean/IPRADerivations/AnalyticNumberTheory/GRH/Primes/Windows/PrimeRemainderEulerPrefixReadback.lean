import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback

/-! Exact readback of the original sampled prime-window fold as a
strict-right Euler-weighted prefix at its actual active cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerPrefixReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right qzero_add qadd_congr)
open GaussianRationalFiniteSum (sum sum_canonical multiply_body_at sum_multiply sum_shift_first)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (lastCutoff arithmeticCoefficient)
open PrimeRemainderObservedEntryFold (Observation sampledBody directSampledBody sampled_fold_exact_prefix direct_sampled_positive)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderEulerWeightReadback (realEulerRow subst_realEulerRow cleared_sampled_row
  real_euler_row_zero natural_congr natural_zero indicator_zero)
open GaussianHarmonicLogarithmName (clock subst_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_residue {m : ℕ} (σ : Fin n → PTm m) (d q i : PTm n) :
    Syn.subst σ (twistedResidue d q i) = twistedResidue (Syn.subst σ d) (Syn.subst σ q) (Syn.subst σ i) := by
  simp only [twistedResidue,subst_inst2,subst_eqb,subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
    one,PTm.subst_succ,PTm.subst_zero]

private theorem arithmetic_at (smoothing : SmoothingData) (i x : PTm n) :
    inst2 (arithmeticCoefficient smoothing) i x =
      twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i*
      Lam wt i (pairT (scalarAt smoothing.mesh x) (fact (scalarAt smoothing.horizon x)))*
      quo (fact (scalarAt smoothing.cutoff x)) i := by
  change Syn.subst ![i,x] (arithmeticCoefficient smoothing) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem weighted_at (w f : PTm 2) (i x : PTm n) :
    inst2 (weightedBody w f) i x = qmul (naturalPoint (inst2 w i x)) (inst2 f i x) := by
  simp only [weightedBody,subst_qmul,subst_naturalPoint,inst2]

private def selectedRow (data : Observation) (smoothing : SmoothingData) (i x : PTm n) : PTm n :=
  qmul (naturalPoint (twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i))
    (realEulerRow (pw (scalarAt data.grid.scale x) (num 3)) (scalarAt data.weightClock x)
      (clock (scalarAt data.logarithmClock x)) (scalarAt data.order x) i)

ipra_subst selectedRow [subst_residue,subst_scalarAt,subst_naturalPoint,subst_realEulerRow,subst_clock,pw,subst_ap2,PTm.subst_num]

/-- The literal selector multiplied by the Euler row without the common
factorial scale. -/
def selectedBody (data : Observation) (smoothing : SmoothingData) : PTm 2 :=
  selectedRow data smoothing (var 0) (var 1)

theorem selected_at (data : Observation) (smoothing : SmoothingData) (i x : PTm n) :
    inst2 (selectedBody data smoothing) i x = selectedRow data smoothing i x := by
  simp only [selectedBody,inst2,subst_selectedRow,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem selected_zero (data : Observation) (smoothing : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectedBody data smoothing) zero x ≐ qzero := by
  rw [selected_at]
  exact (qmul_congr (.eqRefl _) (real_euler_row_zero _ _ _ _)).eqTrans (qmul_zero_right _)

private theorem arithmetic_zero (smoothing : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (arithmeticCoefficient smoothing) zero x ≐ zero := by
  rw [arithmetic_at]
  have lamZero : Γ ⊢[PRAAx] Lam wt zero (pairT (scalarAt smoothing.mesh x) (fact (scalarAt smoothing.horizon x))) ≐ zero :=
    (RetainedWeightedMangoldtAgreement.weighted_mangoldt_at wt zero _).eqTrans (mul_eq_zero_of_left indicator_zero)
  exact mul_eq_zero_of_left (mul_eq_zero_of_right lamZero)

open GammaEulerConstantName (mesh)

private theorem row_readback (data : Observation) (smoothing : SmoothingData) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x)) :
    let S := naturalPoint (fact (scalarAt smoothing.cutoff x)*fact (scalarAt smoothing.horizon x))
    Γ ⊢[PRAAx] inst2 (weightedBody (arithmeticCoefficient smoothing) (directSampledBody data)) i x ≐
      qmul S (inst2 (selectedBody data smoothing) i x) := by
  intro S
  refine (lt_or_le zero i).orE ?_ ?_
  · let Δ := lt zero i :: Γ
    let N := scalarAt smoothing.cutoff x
    let L := scalarAt smoothing.horizon x
    let l := clock (scalarAt data.logarithmClock x)
    let M := scalarAt smoothing.mesh x
    let R := twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i
    have rowLam : Δ ⊢[PRAAx] Lam wt i (pairT M (fact L)) ≐ Lam wt i (pairT (mesh l) (fact L)) := by
      ipra_congr (Lam wt (var 0) (pairT (var 1) (var 2)) : PTm 3)
        with [.eqRefl i,hM.wk,.eqRefl (fact L)] using [subst_ap2,subst_pairT,PTm.subst_succ]
    have coeff : Δ ⊢[PRAAx] inst2 (arithmeticCoefficient smoothing) i x ≐
        R*Lam wt i (pairT (mesh l) (fact L))*quo (fact N) i := by
      rw [arithmetic_at]
      exact congrMul (congrMul (.eqRefl _) rowLam) (.eqRefl _)
    have horizon : Δ ⊢[PRAAx] le (mesh l*i) L :=
      le_congr (congrMul hM.wk (.eqRefl _)) (.eqRefl _) (le_trans (mul_le_mul_left M hi.wk) hL.wk)
    rw [weighted_at,selected_at]
    exact (qmul_congr (natural_congr coeff) (direct_sampled_positive data i x Prf.hyp0)).eqTrans
      (cleared_sampled_row _ _ N L _ _ l _ i Prf.hyp0 hi.wk horizon)
  · let Δ := le i zero :: Γ
    have e : Δ ⊢[PRAAx] i ≐ zero := (monus_zero i).eqSymm.eqTrans Prf.hyp0
    have cc := (congrInst2 (arithmeticCoefficient smoothing) e (.eqRefl x)).eqTrans (arithmetic_zero smoothing x)
    have target := (congrInst2 (selectedBody data smoothing) e (.eqRefl x)).eqTrans (selected_zero data smoothing x)
    rw [weighted_at]
    exact ((qmul_congr ((natural_congr cc).eqTrans natural_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqTrans
      ((qmul_congr (.eqRefl _) target).eqTrans (qmul_zero_right _)).eqSymm

/-- Read the whole original observed fold at its actual active cutoff,
cancel the reciprocal factorial, and retain the exact strict-right
Euler rows and the literal signed-quadratic selector. -/
theorem sampled_fold_as_euler_prefix (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid (pred data.length)) x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x)) :
    let N := scalarAt smoothing.cutoff x
    let X := scalarAt (lastCutoff data.grid (pred data.length)) x
    let S := naturalPoint (fact N*fact (scalarAt smoothing.horizon x))
    Γ ⊢[PRAAx] sum (weightedBody (arithmeticCoefficient smoothing) (sampledBody data)) (succ N) x ≐
      qmul S (sum (shiftBody (selectedBody data smoothing)) X x) := by
  intro N X S
  let g := selectedBody data smoothing
  let f := weightedBody (arithmeticCoefficient smoothing) (directSampledBody data)
  have mask := sampled_fold_exact_prefix data (arithmeticCoefficient smoothing) N x hS hH hN
  have normalized : Γ ⊢[PRAAx] sum f (succ X) x ≐
      sum (GaussianRationalFiniteSum.multiplyBody g) (succ X) (pairT S x) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded f (GaussianRationalFiniteSum.multiplyBody g) (succ X) x (pairT S x)
      (.allI (.impI ?_))
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (sh X)) :: Γ.map Fm.shift
    have raw : Δ ⊢[PRAAx] le j (sh X) := Order.le_of_lt_succ Prf.hyp0
    have hN' : Δ ⊢[PRAAx] le (sh X) (scalarAt smoothing.cutoff (sh x)) := by
      simpa only [Δ,N,X,sh,Fm.shift,Syn.shift,subst_scalarAt,subst_le] using hN.shift.wk
    have hM' : Δ ⊢[PRAAx] scalarAt smoothing.mesh (sh x) ≐ mesh (clock (scalarAt data.logarithmClock (sh x))) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_scalarAt,Fm.subst_eq,mesh,GammaEulerConstantName.unit,
        subst_clock,PTm.subst_mul,subst_ap2,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero] using hM.shift.wk
    have hL' : Δ ⊢[PRAAx] le (scalarAt smoothing.mesh (sh x)*scalarAt smoothing.cutoff (sh x))
        (scalarAt smoothing.horizon (sh x)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_scalarAt,subst_le,PTm.subst_mul] using hL.shift.wk
    have read : sh S = naturalPoint (fact (scalarAt smoothing.cutoff (sh x))*fact (scalarAt smoothing.horizon (sh x))) := by
      simp only [S,N,sh,Syn.shift,subst_naturalPoint,subst_scalarAt,fact,subst_ap2,PTm.subst_mul,PTm.subst_zero]
    have entered : Δ ⊢[PRAAx] inst2 f j (sh x) ≐ qmul (sh S) (inst2 g j (sh x)) := by
      rw [read]
      exact row_readback data smoothing j (sh x) (le_trans raw hN') hM' hL'
    simpa only [Δ,j,sh,Syn.shift,PTm.subst_succ,subst_pairT] using
      entered.eqTrans (multiply_body_at g (sh S) j (sh x)).eqSymm
  have removeZero : Γ ⊢[PRAAx] sum g (succ X) x ≐ sum (shiftBody g) X x :=
    (sum_shift_first g X x).eqTrans ((qadd_congr (selected_zero data smoothing x) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact mask.eqTrans (normalized.eqTrans ((sum_multiply g S (succ X) x).eqTrans (qmul_congr (.eqRefl _) removeZero)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerPrefixReadback
