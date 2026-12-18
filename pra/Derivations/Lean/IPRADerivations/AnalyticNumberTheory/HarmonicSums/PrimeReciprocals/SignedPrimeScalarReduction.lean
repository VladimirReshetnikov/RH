import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeScalarCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicProgram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedRatio

/-! # Collapse two arbitrary level models to one list of scalar ratios

Pack the prime and the initial parameter into a single key. The
resulting scalar code, each step ratio and the full volume ratio
agree with the old model comparison, including their normalizations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LevelModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (packed_at)
open GRH.TerminalGainFold (weighted)
open PolynomialBisection (zle_congr zle_refl)
open CyclicProgram (parameter parameter_at)
open RationalArgmin (rationalEq)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (subst_multiply)
open RationalChainVolume (volume quotient_volume)
open RationalDivision (divide divide_congr subst_divide rationalEq_of_eq rationalEq_symm)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (ratProd triProd_regular)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalPrimeValuation (nonzero value_multiply subst_value)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_divide)
open RationalProductValues (pointwiseQuotient quotient_regular divide_one_of_quotient)
open RationalPulledMetric (normalized_amount)
open RationalScalarPowerGaussianEmbedding (powerF)

variable {Δ : List (Fm PTm 2)} {v m : PTm 1} (X Y : LevelModel)

private def pack (r : PTm 2) : PTm 1 := inst2 r (fstT (var 0)) (sndT (var 0))

private theorem unpack (r : PTm 2) :
    Δ ⊢[PRAAx] readAt (pack r) (pairT (var 0) (var 1)) ≐ r := by
  unfold readAt pack
  simp only [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  simpa only [inst2_vars] using congrInst2 (Γ := Δ) r (fst_pair (var 0) (var 1))
    (snd_pair (var 0) (var 1))

def reduce (v m : PTm 1) : ScalarLevel :=
  let t := divide (inst2 X.step (var 0) (parameter X.key)) (inst2 Y.step (var 0) (parameter Y.key))
  ⟨pack (Syn.shift v),pack (divide (X.scalar m) (Y.scalar m)),t,pairT (var 0) (var 1)⟩

theorem reduce_dim (v m : PTm 1) :
    Δ ⊢[PRAAx] readAt (X.reduce Y v m).d (X.reduce Y v m).key ≐ Syn.shift v :=
  unpack _

theorem reduce_scale (v m : PTm 1) :
    Δ ⊢[PRAAx] (X.reduce Y v m).scalar ≐ divide (X.scalar m) (Y.scalar m) :=
  unpack _

theorem reduce_scalar (v m : PTm 1) :
    Δ ⊢[PRAAx] divide (X.reduce Y v m).scalar scalarOne ≐ divide (X.scalar m) (Y.scalar m) :=
  divide_one_of_quotient (rationalEq_of_eq (X.reduce_scale Y v m))

private theorem prime_key {Θ : List (Fm PTm 3)} (k : PTm 2) :
    Θ ⊢[PRAAx] inst2 (parameter k) (var 0) (Syn.shift (pairT (var 0) (var 1))) ≐ Syn.shift k := by
  have e := congrArg (fun b : PTm 2 => Syn.shift b) (inst2_vars k)
  simp only [Syn.shift,subst_inst2,Syn.subst_var] at e
  simp only [Syn.shift,subst_pairT,Syn.subst_var,← e]
  exact parameter_at _ _ _ _

theorem reduce_step {Θ : List (Fm PTm 3)} (v m : PTm 1) :
    let L := X.reduce Y v m
    Θ ⊢[PRAAx] inst2 L.T (var 0) (Syn.shift L.key) ≐
      divide (inst2 X.step (var 0) (Syn.shift X.key)) (inst2 Y.step (var 0) (Syn.shift Y.key)) := by
  dsimp only [reduce]
  rw [inst2,subst_divide]
  simp only [subst_inst2,Syn.subst_var,Matrix.cons_val_zero]
  exact divide_congr (congrInst2 _ (.eqRefl _) (prime_key X.key))
    (congrInst2 _ (.eqRefl _) (prime_key Y.key))

theorem reduce_pointwise (v m : PTm 1) :
    let L := X.reduce Y v m
    Δ ⊢[PRAAx] pointwiseQuotient X.step Y.step L.T (Syn.shift m) X.key Y.key L.key :=
  .allI (.impI (X.reduce_step Y v m))

theorem scalar_live (h : Δ ⊢[PRAAx] X.required v m) : Δ ⊢[PRAAx] nonzero (X.scalar m) := by
  dsimp only [required] at h
  ipra_rcases h as ⟨_,_,_,hz,hc,_⟩
  exact (value_multiply two _ _ prime_two hz (triProd_regular hc)).andE₁

theorem reduce_required (a : Δ ⊢[PRAAx] X.required v m) (b : Δ ⊢[PRAAx] Y.required v m) :
    Δ ⊢[PRAAx] (X.reduce Y v m).required v m := by
  have nz := (value_divide two _ _ prime_two (X.scalar_live a) (Y.scalar_live b)).andE₁
  exact .andI (X.reduce_dim Y v m) (.andI
    (nonzero_of_rationalEq nz (rationalEq_of_eq (X.reduce_scale Y v m)))
    (quotient_regular (X.reduce_pointwise Y v m) a.andE₂.andE₂.andE₂.andE₂.andE₂
      b.andE₂.andE₂.andE₂.andE₂.andE₂))

theorem amount_volume (a : Δ ⊢[PRAAx] X.required v m) :
    Δ ⊢[PRAAx] X.amount m ≐ volume X.A X.step (X.scalar m) (Syn.shift v) (Syn.shift m) X.key := by
  exact (normalized_amount X.S X.C X.d X.q X.Z a.andE₂.andE₂.andE₁).eqTrans
    (multiply_congr (congrAp2 powerF a.andE₁ (.eqRefl _)) (.eqRefl _))

theorem reduce_volume (a : Δ ⊢[PRAAx] X.required v m) (b : Δ ⊢[PRAAx] Y.required v m)
    (same : Δ ⊢[PRAAx] rationalEq (ratProd X.A (Syn.shift m) X.key) (ratProd Y.A (Syn.shift m) Y.key)) :
    Δ ⊢[PRAAx] divide ((X.reduce Y v m).volume m) scalarOne ≐ divide (X.amount m) (Y.amount m) := by
  have e := quotient_volume (X.scalar m) (Syn.shift v)
    a.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₁ (Y.scalar_live b)
    b.andE₂.andE₂.andE₂.andE₂.andE₂ same (X.reduce_pointwise Y v m)
  refine (divide_congr ?_ (.eqRefl scalarOne)).eqTrans
    ((divide_one_of_quotient (rationalEq_symm e)).eqTrans
      (divide_congr (X.amount_volume a) (Y.amount_volume b)).eqSymm)
  exact multiply_congr (congrAp2 powerF (X.reduce_dim Y v m) (X.reduce_scale Y v m)) (.eqRefl _)

theorem reduce_charge {Θ : List (Fm PTm 3)} (W : LiftComparison) (v m S : PTm 1) :
    Θ ⊢[PRAAx] ZT.eq ((X.reduce Y v m).directCharge W.L.factor W.u S)
      (W.compactAmount X Y S) := by
  unfold ScalarLevel.directCharge LiftComparison.compactAmount
  ipra_rw [X.reduce_step Y v m] using
    [ZT.subst_eq,ZT.subst_neg,ZT.subst_mul,subst_value,subst_multiply]
  exact ZT.derive rfl

theorem reduce_rows {Θ : List (Fm PTm 3)} (W : LiftComparison) (v m S : PTm 1) :
    Θ ⊢[PRAAx] ZT.eq
      ((weighted ((X.reduce Y v m).directRows W.L.factor W.u S) one).val
        (var 0) (pairT (var 1) (var 2)))
      ((weighted (W.compactRows X Y S) one).val (var 0) (pairT (var 1) (var 2))) := by
  apply ZT.derive
  exact (ZT.toZ_eq (packed_at ((X.reduce Y v m).directCharge W.L.factor W.u S))).trans
    ((ZT.toZ_eq (X.reduce_charge Y W v m S)).trans (ZT.toZ_eq (packed_at (W.compactAmount X Y S))).symm)

theorem reduce_bound {Γ : List (Fm PTm 1)} (W : LiftComparison) (v m S N : PTm 1) :
    Γ ⊢[PRAAx] rowBound ((X.reduce Y v m).directRows W.L.factor W.u S)
      (W.compactRows X Y S) m N := by
  unfold rowBound
  ipra_enter [_hi,_hp,_hj]
  exact zle_congr (ZT.toZ_eq (X.reduce_rows Y W v m S)).symm rfl (zle_refl _)

#print axioms reduce_scalar
#print axioms reduce_step
#print axioms reduce_required
#print axioms amount_volume
#print axioms reduce_volume
#print axioms reduce_rows
#print axioms reduce_bound

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LevelModel
