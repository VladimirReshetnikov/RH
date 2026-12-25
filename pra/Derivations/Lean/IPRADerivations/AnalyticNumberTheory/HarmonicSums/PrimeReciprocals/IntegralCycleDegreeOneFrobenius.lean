import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ConductorKummerRadicalOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneFrobeniusSplitting

/-! # Unconditional degree-1 Frobenius congruence from an `integralCycle`

Proves `rem m K ≐ rem one K` (and `gcd r m ≐ one ∧ rem m r ≐ rem one r`
for every divisor `r ∣ K`) at every degree-1 prime kernel `(T, m)` of
`p.enlarged` above an explicit primitive-recursive adjugate-weight bound
`cycleWeightBound U d K`, with zero prime-power factorization and zero CRT:

1. **Section 1 (`cycleWeightBound` and adjugate witness)**:
   - `cycleWeightBound U d K := ∑_{j < K} weight (U^j - I_d) d`.
   - `weight_pos_of_nonzero_det` and `weight_sub_le_cycleWeightBound`.
2. **Section 2 (General Frobenius congruence from `integralCycle`)**:
   - `rem_eq_one_of_integralCycle`: any `p : OrderProgram` with
     `integralCycle p.E p.e U p.d K` forces `rem m K ≐ rem one K` at every
     degree-1 prime kernel `(T, m)` of `p.enlarged` with `cycleWeightBound U p.d K < m`.
   - `rem_eq_one_of_blockShift_integralCycle`: any degree-`N` block-shift
     extension `p` over `q` inherits `rem m K ≐ rem one K` from any
     `integralCycle q.E q.e U q.d K` with the SAME base cutoff
     `cycleWeightBound U q.d K < m` (via `blockShift_firstBlock_regular` and
     `matKron I_N (adj ...)` — no `freePowers` needed on `p`!).
3. **Section 3 (Conductor specializations & `htag_one`-free Wave 100 corollaries)**:
   - `Conductor.cyclotomicOrder_frob_mod_one`.
   - `Conductor.radicalOrder_frob_mod_one`.
   - `Conductor.radicalOrder_eulerProjection_modResidueTag`,
     `Conductor.radicalOrder_unimodular_orbit_locks_modResidueTag`, and
     `Conductor.radicalOrder_coprime_orbit_locks_modResidueTag`, discharging
     `htag_one` completely for `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`).

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn (lastPower op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matMul_zero_right matNeg zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode (code latticeCoords subst_code subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (freePowers freePowers_at integralCycle power power_matKron power_of_matEq power_succ
   power_zero subst_power)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion inclusion_integer projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (adj weight subst_weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_identity integer_kron integer_mul integer_neg
   integer_power integer_regular integer_zero subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matKron_id matKron_scale_right matKron_sub_right)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_right subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matSub matSub_congr_matEq matSub_self subst_matSub)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul inRegAlg inRegAlg_id inRegAlg_regRep inRegAlg_sub isRatAlg regRep stdCol
   subst_algCoords)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order
  (order_cong order_dvd_of_pow order_dvd_totient phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction blockShift_firstBlock_regular embedOver embedOver_add embedOver_mul
   embedOver_scale embedOver_spec embedOver_unit inst2_modResidueTag isBlockShiftTable
   kernelEval kernelEval_add kernelEval_eq_rem_of_code kernelEval_mul kernelEval_natScalar
   kernelEval_spec kernelEval_unit kernelEval_zero kummerLagrangeInv kummerLagrangeScale
   lagrangeProd modResidueTag radicalOrder_isBlockShiftTable rectKrylov scalarCodeMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Division (div_mod_of_lt rem_add_mul rem_idempotent rem_mul_congr_all
  rem_rem_of_factor)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedPreimage subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Explicit adjugate-weight cutoff for an integralCycle
-- ============================================================================

section CycleWeightCutoff

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cycleWeightBody : PTm 2 :=
  let U := fstT (var 1)
  let d := sndT (var 1)
  weight (matSub (power U d (var 0)) (identityMat d) d d) d

/-- Primitive-recursive upper bound `∑_{j < K} |det(U^j - I_d)|` on the adjugate
scalars witnessing that no proper power `1 ≤ j < K` of `U` collapses modulo `m`. -/
def cycleWeightBound (U d K : PTm n) : PTm n :=
  ap2 (sumF cycleWeightBody) K (pairT U d)

private theorem cycleWeightBody_at (U d j : PTm n) :
    Γ ⊢[PRAAx] inst2 cycleWeightBody j (pairT U d) ≐
      weight (matSub (power U d j) (identityMat d) d d) d := by
  ipra_eval [cycleWeightBody, subst_weight, subst_matSub, subst_power, subst_identityMat]

/-- For every `j < K`, `weight (U^j - I_d) d ≤ cycleWeightBound U d K`. -/
theorem weight_sub_le_cycleWeightBound {U d K j : PTm n} (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] le (weight (matSub (power U d j) (identityMat d) d d) d)
      (cycleWeightBound U d K) :=
  le_congr (cycleWeightBody_at U d j) (.eqRefl _) (term_le_sum cycleWeightBody hj)

/-- Any matrix with nonzero determinant has positive integer weight `1 ≤ weight A d`. -/
theorem one_le_weight_of_nonzero {A d : PTm n} (hnz : Γ ⊢[PRAAx] nonzero (determinant A d)) :
    Γ ⊢[PRAAx] le one (weight A d) :=
  hnz

attribute [irreducible] cycleWeightBody cycleWeightBound

end CycleWeightCutoff

-- ============================================================================
-- Section 2: General Frobenius congruence from an integralCycle
-- ============================================================================

section IntegralCycleFrobenius

private theorem integer_sub_w101 {n : ℕ} {Γ : List (Fm PTm n)} {A B m k : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A m k) (ib : Γ ⊢[PRAAx] integerRect B m k) :
    Γ ⊢[PRAAx] integerRect (matSub A B m k) m k :=
  integer_add ia (integer_neg ib)

private theorem rem_eq_one_of_dvd_rem_one {n : ℕ} {Γ : List (Fm PTm n)} {m K r : PTm n}
    (hdvd : Γ ⊢[PRAAx] dvd r K) (hrem : Γ ⊢[PRAAx] rem m K ≐ rem one K) :
    Γ ⊢[PRAAx] rem m r ≐ rem one r := by
  have hfac := factor_of_dvd hdvd
  exact (rem_rem_of_factor hfac).eqSymm.eqTrans
    ((congrAp2 remF hrem (.eqRefl r)).eqTrans (rem_rem_of_factor hfac))

private theorem gcd_one_of_rem_one {n : ℕ} {Γ : List (Fm PTm n)} {m r : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (_hm : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m r ≐ rem one r) :
    Γ ⊢[PRAAx] gcd r m ≐ one := by
  have hg := Gcd.gcd_dvd_all (Γ := Γ) r m
  have hg_one : Γ ⊢[PRAAx] dvd (gcd r m) one :=
    (rem_eq_one_of_dvd_rem_one hg.andE₁ hrem).eqSymm.eqTrans hg.andE₂
  refine .orE (zero_or_succ (gcd r m)) ?_ ?_
  · have hr0 := (Division.rem_by_zero r).eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl r) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₁)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hr0 hr.wk) (zero_le _)))
  · exact le_antisymm (dvd_le_of_pos hg_one.wk (Common.pos_of_one_le (le_refl one)))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le! : _ ⊢[PRAAx] le one (succ (pred (gcd r m)))))

private theorem coprime_of_pow_rem_one {n : ℕ} {Γ : List (Fm PTm n)} {ω m K : PTm n}
    (hm : Γ ⊢[PRAAx] prime m) (hK : Γ ⊢[PRAAx] le one K)
    (hωK : Γ ⊢[PRAAx] rem (pw ω K) m ≐ rem one m) :
    Γ ⊢[PRAAx] gcd ω m ≐ one := by
  have hm1 : Γ ⊢[PRAAx] le one m := le_trans Common.one_le_two hm.andE₁
  have h1m : Γ ⊢[PRAAx] rem one m ≐ one :=
    (div_mod_of_lt (Common.pos_of_one_le hm1) hm.andE₁).andE₂
  have hg := Gcd.gcd_dvd_all (Γ := Γ) ω m
  refine .orE (zero_or_succ (gcd ω m)) ?_ ?_
  · have hm0 := (Division.rem_by_zero m).eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₂)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hm0 hm1.wk) (zero_le _)))
  · refine .orE (zero_or_succ (pred (gcd ω m))) ?_ ?_
    · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
    · let Δ2 := (pred (gcd ω m) ≐ succ (pred (pred (gcd ω m)))) ::
        (gcd ω m ≐ succ (pred (gcd ω m))) :: Γ
      have h2g : Δ2 ⊢[PRAAx] le two (gcd ω m) :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hgm := prime_eq_of_dvd hm.wk.wk h2g hg.wk.wk.andE₂
      have hm_dvd_w := (congrAp2 remF (.eqRefl ω) hgm.eqSymm).eqTrans hg.wk.wk.andE₁
      have hk : Δ2 ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK.wk.wk
      have h0_pow := (congrAp2 remF ((Combinatorics.BinomialTheorem.congrPw (.eqRefl ω) hk).eqTrans
        (pw_succ ω _)) (.eqRefl m)).eqTrans
        ((rem_mul_congr_all (.eqRefl _) (hm_dvd_w.eqTrans (rem_zero m).eqSymm)).eqTrans
          ((congrAp2 remF (mul_zero _) (.eqRefl m)).eqTrans (rem_zero m)))
      exact .botE _ (succ_ne_zero (h1m.wk.wk.eqSymm.eqTrans (hωK.wk.wk.eqSymm.eqTrans h0_pow)))

private theorem power_id_w101 {n : ℕ} {Γ : List (Fm PTm n)} (N k : PTm n) :
    Γ ⊢[PRAAx] matEq (power (identityMat N) N k) (identityMat N) N N := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · exact matEq_of_eq (power_zero (identityMat N) N)
  · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
    ipra_scope j sh Δ
    exact ipra_chain matEq_trans [
      matEq_of_eq (power_succ (identityMat (sh N)) (sh N) j),
      matMul_congr_right (identityMat (sh N)) (sh N) (sh N) (sh N) ih,
      matMul_id_left (identityMat (sh N)) (sh N) (sh N)]

private theorem lt_of_two_add_le {n : ℕ} {Γ : List (Fm PTm n)} {B m : PTm n}
    (h : Γ ⊢[PRAAx] le (two + B) m) : Γ ⊢[PRAAx] lt B m := by
  unfold lt
  ipra_le! with [h]

private theorem kernelEval_congr_w101 {M : PRAModel} {x : M.V} {F u d D_F T m X Y : PTm 1}
    (ord : orderData F u d D_F ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (k : PrimeKernel M x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (heq : matEq X Y d one ∈ theory M x) :
    (kernelEval F u d T m X ≐ kernelEval F u d T m Y) ∈ theory M x := by
  have spY := kernelEval_spec ord hm k hdeg iy
  have hcode : (code (idealKernel F (identityMat d) d T m) d X ≐
      code (idealKernel F (identityMat d) d T m) d
        (scaleMat (natCode (kernelEval F u d T m Y)) u d one)) ∈ theory M x := by
    ipra_derive [ord, hm, it := k.integral, ix, iy, heq, hcY := spY.2]
    have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
    have hdiff := RationalCosetCode.code_eq_of_difference hK.andE₁ hK.andE₂.andE₁
      ord.andE₂.andE₂.andE₂.andE₂ ix iy (integer_zero d one)
      (ipra_chain matEq_trans [
        matSub_congr_matEq heq (matEq_refl Y d one),
        matSub_self Y d one,
        matEq_symm (matMul_zero_right d d one (idealKernel F (identityMat d) d T m))])
    exact hdiff.eqTrans hcY
  have hrem := kernelEval_eq_rem_of_code ord hm k hdeg ix hcode
  ipra_derive [hm, hrem, hlt := spY.1]
  exact hrem.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hlt).andE₂

private theorem embedOver_congr_w101 {M : PRAModel} {x : M.V} (p : OrderProgram) {X Y : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (heq : matEq X Y p.d one ∈ theory M x) :
    matEq (embedOver p X) (embedOver p Y) p.d one ∈ theory M x := by
  ipra_derive [ord, ix, iy, heq]
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hch, _⟩
  have bf := stage_full ord a hch (le_refl p.d)
  exact cancel_left bf.andE₂ (ipra_chain matEq_trans [
    (embedOver_spec ord ix).andE₂,
    scaleMat_congr_matEq (rationalEq_refl _) heq,
    matEq_symm (embedOver_spec ord iy).andE₂])

private def overEvalW101 (p : OrderProgram) (T m X : PTm 1) : PTm 1 :=
  kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p X)

private def overEvalTermW101 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) : PTm 2 :=
  let K := idealKernel (Syn.shift p.enlarged.E) (identityMat (Syn.shift p.d))
    (Syn.shift p.d) (Syn.shift T) (Syn.shift m)
  let emb := latticeCoords (Syn.shift p.basis) (Syn.shift p.d)
    (scaleMat (natCode (Syn.shift p.denom)) col (Syn.shift p.d) one)
  boundedPreimage scalarCodeMap (Syn.shift m)
    (pairT K (pairT (Syn.shift p.d) (Syn.shift p.enlarged.e))) (code K (Syn.shift p.d) emb)

private theorem subst_overEvalTermW101 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) (t : PTm 1) :
    Syn.subst (Syn.inst t) (overEvalTermW101 p T m col) =
      overEvalW101 p T m (Syn.subst (Syn.inst t) col) := by
  simp only [overEvalTermW101, overEvalW101, kernelEval, embedOver,
    subst_boundedPreimage, subst_code, subst_latticeCoords, subst_scaleMat, subst_natCode,
    subst_idealKernel, subst_identityMat, subst_pairT, InductTactics.subst_one,
    Syn.subst_inst_shift]

private theorem overEvalW101_power {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U : PTm 1} (k : PTm 1)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hU_reg : inRegAlg p.E p.e p.d U ∈ theory M x)
    (hU_int : integerRect U p.d p.d ∈ theory M x) :
    (overEvalW101 p T m (algCoords (power U p.d k) p.e p.d) ≐
      rem (pw (overEvalW101 p T m (algCoords U p.e p.d)) k) m) ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  let X := algCoords U p.e p.d
  have ix : integerRect X p.d one ∈ theory M x := by
    ipra_derive [ord, hU_int]; exact integer_mul hU_int ord.andE₂.andE₂.andE₁
  have hU_eq : matEq (regRep p.E p.d X) U p.d p.d ∈ theory M x := by
    ipra_derive [hU_reg]; exact matEq_symm hU_reg
  let ω := overEvalW101 p T m X
  let col : PTm 2 := algCoords (power (Syn.shift U) (Syn.shift p.d) (var 0)) (Syn.shift p.e) (Syn.shift p.d)
  let ψ : Fm PTm 2 := (overEvalTermW101 p T m col ≐ rem (pw (Syn.shift ω) (var 0)) (Syn.shift m))
  have hsub (t : PTm 1) : ψ.subst (Syn.inst t) =
      (overEvalW101 p T m (algCoords (power U p.d t) p.e p.d) ≐ rem (pw ω t) m) := by
    rw [Fm.subst_eq, subst_overEvalTermW101]
    simp only [col, subst_algCoords, subst_power, rem, pw, subst_ap2,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  have hbase : ψ.subst (Syn.inst zero) ∈ theory M x := by
    rw [hsub zero]
    have hu_eq : matEq (algCoords (power U p.d zero) p.e p.d) p.e p.d one ∈ theory M x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_zero U p.d)))
        (matMul_id_left p.e p.d one)
    have i0 : integerRect (algCoords (power U p.d zero) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ord, hU_int]
      exact integer_mul (integer_power zero hU_int) ord.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory M x := by
      ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁
    have h0 := embedOver_congr_w101 p ord i0 ie hu_eq
    have ei0 : integerRect (embedOver p (algCoords (power U p.d zero) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ord, i0]; exact (embedOver_spec ord i0).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr_w101 ordE hm pk hdeg ei0 eie h0
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hc, h1]
    exact hc.eqTrans (h1.eqTrans
      ((div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂.eqSymm.eqTrans
        (congrAp2 remF (pw_zero ω).eqSymm (.eqRefl m))))
  have hstep : ∀ t : PTm 1, ψ.subst (Syn.inst t) ∈ theory M x →
      ψ.subst (Syn.inst (succ t)) ∈ theory M x := by
    intro t ht
    rw [hsub t] at ht
    rw [hsub (succ t)]
    have it : integerRect (algCoords (power U p.d t) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ord, hU_int]
      exact integer_mul (integer_power t hU_int) ord.andE₂.andE₂.andE₁
    have ist : integerRect (algCoords (power U p.d (succ t)) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ord, hU_int]
      exact integer_mul (integer_power (succ t) hU_int) ord.andE₂.andE₂.andE₁
    have ipr : integerRect (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ord, ix, it]; exact integer_product ord.andE₂.andE₁ ix it
    have hstep_eq : matEq (algCoords (power U p.d (succ t)) p.e p.d)
        (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [hU_eq]
      exact ipra_chain matEq_trans [
        matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_succ U p.d t)),
        matMul_assoc U (power U p.d t) p.e p.d p.d p.d one,
        matMul_congr_left (algCoords (power U p.d t) p.e p.d) p.d p.d one (matEq_symm hU_eq)]
    have hemb : matEq (embedOver p (algCoords (power U p.d (succ t)) p.e p.d))
        (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power U p.d t) p.e p.d)))
        p.d one ∈ theory M x := by
      have h1 := embedOver_congr_w101 p ord ist ipr hstep_eq
      have h2 : matEq (embedOver p (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)))
          (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power U p.d t) p.e p.d)))
          p.d one ∈ theory M x := by
        ipra_derive [ord, ix, it]; exact embedOver_mul ord ix it
      ipra_derive [h1, h2]; exact matEq_trans h1 h2
    have eist : integerRect (embedOver p (algCoords (power U p.d (succ t)) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ord, ist]; exact (embedOver_spec ord ist).andE₁
    have eiX : integerRect (embedOver p X) p.d one ∈ theory M x := by
      ipra_derive [ord, ix]; exact (embedOver_spec ord ix).andE₁
    have eit : integerRect (embedOver p (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ord, it]; exact (embedOver_spec ord it).andE₁
    have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p X)
        (embedOver p (algCoords (power U p.d t) p.e p.d))) p.d one ∈ theory M x := by
      ipra_derive [ordE, eiX, eit]; exact integer_product ordE.andE₂.andE₁ eiX eit
    have hc := kernelEval_congr_w101 ordE hm pk hdeg eist eipr hemb
    have hm_ev := kernelEval_mul ordE hm pk hdeg eiX eit
    ipra_derive [hm, hc, hm_ev, ht]
    have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
    have hrem_t := (congrAp2 remF ht (.eqRefl m)).eqTrans (rem_idempotent hm_pos)
    exact hc.eqTrans (hm_ev.eqTrans
      ((rem_mul_congr_all (.eqRefl (rem ω m)) hrem_t).eqTrans
        (congrAp2 remF ((mul_comm ω (pw ω t)).eqTrans (pw_succ ω t).eqSymm) (.eqRefl m))))
  have hres := term_induction M x ψ trivial hbase hstep k
  rwa [hsub k] at hres

/-- Shared order-`K` Frobenius engine: given an integral regular matrix `U` on `p`
with `U^K ≈ I_d` and, for every `1 ≤ j < K`, an integral matrix `R_j` and positive
scalar `w_j < m` with `(U^j - I_d) · R_j ≈ w_j · I_d`, every degree-1 prime kernel
`(T, m)` of `p.enlarged` satisfies `rem m K ≐ rem one K`. -/
private theorem rem_eq_one_of_cycle_witnesses {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U K : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hU_reg : inRegAlg p.E p.e p.d U ∈ theory M x)
    (hU_int : integerRect U p.d p.d ∈ theory M x)
    (hU_per : matEq (power U p.d K) (identityMat p.d) p.d p.d ∈ theory M x)
    (hinv : ∀ j : PTm 1, le one j ∈ theory M x → lt j K ∈ theory M x →
      ∃ R w : PTm 1,
        integerRect R p.d p.d ∈ theory M x ∧
        le one w ∈ theory M x ∧
        lt w m ∈ theory M x ∧
        matEq (matMul (matSub (power U p.d j) (identityMat p.d) p.d p.d) R p.d p.d p.d)
          (scaleMat (natCode w) (identityMat p.d) p.d p.d) p.d p.d ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  let X := algCoords U p.e p.d
  let ω := overEvalW101 p T m X
  have hωK : (rem (pw ω K) m ≐ rem one m) ∈ theory M x := by
    have hpow := overEvalW101_power p K ord hm pk hdeg hU_reg hU_int
    have hK_eq : matEq (algCoords (power U p.d K) p.e p.d) p.e p.d one ∈ theory M x := by
      ipra_derive [hU_per]
      exact matEq_trans (matMul_congr_left p.e p.d p.d one hU_per) (matMul_id_left p.e p.d one)
    have iK : integerRect (algCoords (power U p.d K) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ord, hU_int]; exact integer_mul (integer_power K hU_int) ord.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory M x := by
      ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁
    have hemb := embedOver_congr_w101 p ord iK ie hK_eq
    have eiK : integerRect (embedOver p (algCoords (power U p.d K) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ord, iK]; exact (embedOver_spec ord iK).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr_w101 ordE hm pk hdeg eiK eie hemb
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hpow, hc, h1]
    exact hpow.eqSymm.eqTrans (hc.eqTrans (h1.eqTrans
      (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂.eqSymm))
  have hcop : (gcd ω m ≐ one) ∈ theory M x :=
    ipra_fact [hm, hK, hωK] => coprime_of_pow_rem_one hm hK hωK
  let j := AnalyticNumberTheory.Order.ord ω m
  have hj_dvd_K : dvd j K ∈ theory M x := by
    ipra_derive [hcop, hm, hωK]
    exact order_dvd_of_pow hcop (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)) hωK
  have hj_dvd_phi : dvd j (phi m) ∈ theory M x := by
    ipra_derive [hcop, hm]
    exact order_dvd_totient hcop (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁))
  have hj_cong : (rem (pw ω j) m ≐ rem one m) ∈ theory M x := by
    ipra_derive [hcop, hm]
    exact order_cong hcop (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁))
  have hj_one : le one j ∈ theory M x :=
    of_derivation .nil (by change _ ⊢[PRAAx] le one (succ _); ipra_le!)
  have hj_le_K : le j K ∈ theory M x := by
    ipra_derive [hj_dvd_K, hK]
    exact dvd_le_of_pos hj_dvd_K (Common.pos_of_one_le hK)
  have hj_eq_K : (j ≐ K) ∈ theory M x := by
    rcases Foundations.GeneratedModels.mem_or_iff.mp
        (of_derivation (M := M) (x := x) .nil (lt_or_le j K)) with hlt | hge
    · obtain ⟨R, w, iR, hw1, hwm, hmul_eq⟩ := hinv j hj_one hlt
      let A_j := matSub (power U p.d j) (identityMat p.d) p.d p.d
      let a_j := algCoords A_j p.e p.d
      let r_j := algCoords R p.e p.d
      let z_j := algCoords (power U p.d j) p.e p.d
      have iUj : integerRect (power U p.d j) p.d p.d ∈ theory M x := by
        ipra_derive [hU_int]; exact integer_power j hU_int
      have iAj : integerRect A_j p.d p.d ∈ theory M x := by
        ipra_derive [iUj]; exact integer_sub_w101 iUj (integer_identity p.d)
      have iaj : integerRect a_j p.d one ∈ theory M x := by
        ipra_derive [ord, iAj]; exact integer_mul iAj ord.andE₂.andE₂.andE₁
      have irj : integerRect r_j p.d one ∈ theory M x := by
        ipra_derive [ord, iR]; exact integer_mul iR ord.andE₂.andE₂.andE₁
      have izj : integerRect z_j p.d one ∈ theory M x := by
        ipra_derive [ord, iUj]; exact integer_mul iUj ord.andE₂.andE₂.andE₁
      have ie : integerRect p.e p.d one ∈ theory M x := by
        ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁
      -- Show overEvalW101 p T m a_j = 0
      have ha_add_e : matEq (matAdd a_j p.e p.d one) z_j p.d one ∈ theory M x := by
        ipra_derive []
        have h1 : ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq a_j (matSub z_j p.e p.d one) p.d one :=
          matEq_trans
            (matMul_sub_left (power U p.d j) (identityMat p.d) p.e p.d p.d one)
            (matSub_congr_matEq (matEq_refl z_j p.d one) (matMul_id_left p.e p.d one))
        exact ipra_chain matEq_trans [
          matAdd_congr_matEq h1 (matEq_refl p.e p.d one),
          matAdd_comm _ p.e p.d one,
          matEq_symm (matAdd_assoc p.e z_j (matNeg p.e p.d one) p.d one),
          matAdd_congr_matEq (matAdd_comm p.e z_j p.d one) (matEq_refl _ _ _),
          matAdd_assoc z_j p.e (matNeg p.e p.d one) p.d one,
          matAdd_congr_matEq (matEq_refl z_j p.d one) (matAdd_neg_cancel p.e p.d one),
          matAdd_comm z_j (zeroMat p.d one) p.d one,
          matAdd_zero_left z_j p.d one]
      have iae_sum : integerRect (matAdd a_j p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [iaj, ie]; exact integer_add iaj ie
      have hsum_emb := embedOver_congr_w101 p ord iae_sum izj ha_add_e
      have hsum_add : matEq (embedOver p (matAdd a_j p.e p.d one))
          (matAdd (embedOver p a_j) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ord, iaj, ie]
        exact embedOver_add ord iaj ie
      have eiaj : integerRect (embedOver p a_j) p.d one ∈ theory M x := by
        ipra_derive [ord, iaj]; exact (embedOver_spec ord iaj).andE₁
      have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
        ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
      have eizj : integerRect (embedOver p z_j) p.d one ∈ theory M x := by
        ipra_derive [ord, izj]; exact (embedOver_spec ord izj).andE₁
      have hemb_sum : matEq (matAdd (embedOver p a_j) p.enlarged.e p.d one)
          (embedOver p z_j) p.d one ∈ theory M x := by
        ipra_derive [hsum_add, hsum_emb]; exact matEq_trans (matEq_symm hsum_add) hsum_emb
      have hadd_ev := kernelEval_add ordE hm pk hdeg eiaj eie
      have hsum_ev := kernelEval_congr_w101 ordE hm pk hdeg
        (by ipra_derive [eiaj, eie]; exact integer_add eiaj eie) eizj hemb_sum
      have h1_ev := kernelEval_unit ordE hm pk hdeg
      have hz_ev := overEvalW101_power p j ord hm pk hdeg hU_reg hU_int
      have ha_zero : (overEvalW101 p T m a_j ≐ zero) ∈ theory M x := by
        have hlt_a := (kernelEval_spec ordE hm pk hdeg eiaj).1
        ipra_derive [hm, hadd_ev, hsum_ev, h1_ev, hz_ev, hj_cong, hlt_a]
        have hm1 := le_trans Common.one_le_two hm.andE₁
        have h1m := (div_mod_of_lt (Common.pos_of_one_le hm1) hm.andE₁).andE₂
        have h_eq1 : _ ⊢[PRAAx] rem (overEvalW101 p T m a_j + one) m ≐ one :=
          (congrAp2 remF (congrAdd (.eqRefl _) h1_ev.eqSymm) (.eqRefl m)).eqTrans
            (hadd_ev.eqSymm.eqTrans (hsum_ev.eqTrans (hz_ev.eqTrans (hj_cong.eqTrans h1m))))
        refine .orE (lt_or_le (overEvalW101 p T m a_j + one) m) ?_ ?_
        · refine (fun hseq => ?_)
            ((div_mod_of_lt (Common.pos_of_one_le hm1.wk) Prf.hyp0).andE₂.eqSymm.eqTrans h_eq1.wk)
          ipra_lc (natEq hseq)
        · exact .botE _ (succ_ne_zero (h_eq1.wk.eqSymm.eqTrans
            ((congrAp2 remF
              (le_antisymm (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
                (.eqRefl m) hlt_a.wk) Prf.hyp0)
              (.eqRefl m)).eqTrans
              (dvd_of_multiple (Common.mul_one_right m).eqSymm))))
      -- Now evaluate algMul p.E p.d a_j r_j ≈ scaleMat (natCode w) p.e p.d one
      have ha_reg : matEq (regRep p.E p.d a_j) A_j p.d p.d ∈ theory M x := by
        ipra_derive [ord, hU_reg]
        have hUj_reg := RationalMatrixValuation.regular_power j ord.andE₁.andE₁.andE₁ hU_reg
        have hAj_reg := inRegAlg_sub hUj_reg (inRegAlg_id p.E p.e p.d ord.andE₁.andE₁.andE₁)
        exact matEq_symm hAj_reg
      have hprod_eq : matEq (algMul p.E p.d a_j r_j)
          (scaleMat (natCode w) p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ha_reg, hmul_eq]
        exact ipra_chain matEq_trans [
          matMul_congr_left r_j p.d p.d one ha_reg,
          matEq_symm (matMul_assoc A_j R p.e p.d p.d p.d one),
          matMul_congr_left p.e p.d p.d one hmul_eq,
          scaleMat_mul_right (natCode w) (identityMat p.d) p.e p.d p.d one,
          scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left p.e p.d one)]
      have ipr : integerRect (algMul p.E p.d a_j r_j) p.d one ∈ theory M x := by
        ipra_derive [ord, iaj, irj]; exact integer_product ord.andE₂.andE₁ iaj irj
      have isc : integerRect (scaleMat (natCode w) p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ord]; exact integer_scale w ord.andE₂.andE₂.andE₁
      have hemb_p1 := embedOver_congr_w101 p ord ipr isc hprod_eq
      have hemb_p2 : matEq (embedOver p (algMul p.E p.d a_j r_j))
          (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j)) p.d one ∈ theory M x := by
        ipra_derive [ord, iaj, irj]; exact embedOver_mul ord iaj irj
      have hemb_sc : matEq (embedOver p (scaleMat (natCode w) p.e p.d one))
          (scaleMat (natCode w) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ord, ie]; exact embedOver_scale w ord ie
      have eirj : integerRect (embedOver p r_j) p.d one ∈ theory M x := by
        ipra_derive [ord, irj]; exact (embedOver_spec ord irj).andE₁
      have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j))
          p.d one ∈ theory M x := by
        ipra_derive [ordE, eiaj, eirj]; exact integer_product ordE.andE₂.andE₁ eiaj eirj
      have eisc : integerRect (scaleMat (natCode w) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ordE]; exact integer_scale w ordE.andE₂.andE₂.andE₁
      have hmul_emb : matEq (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j))
          (scaleMat (natCode w) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [hemb_p1, hemb_p2, hemb_sc]
        exact matEq_trans (matEq_symm hemb_p2) (matEq_trans hemb_p1 hemb_sc)
      have hcev := kernelEval_congr_w101 ordE hm pk hdeg eipr eisc hmul_emb
      have hmev := kernelEval_mul ordE hm pk hdeg eiaj eirj
      have hsev := kernelEval_natScalar w ordE hm pk hdeg
      have hw_zero : (rem w m ≐ zero) ∈ theory M x := by
        ipra_derive [hm, hcev, hmev, hsev, ha_zero]
        have h1 := hsev.eqSymm.eqTrans (hcev.eqSymm.eqTrans hmev)
        exact h1.eqTrans ((rem_mul_congr_all (congrAp2 remF ha_zero (.eqRefl m)) (.eqRefl _)).eqTrans
          ((congrAp2 remF (zero_mul _) (.eqRefl m)).eqTrans (rem_zero m)))
      have hwm_rem : (rem w m ≐ w) ∈ theory M x := by
        ipra_derive [hm, hwm]
        exact (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)) hwm).andE₂
      ipra_derive [hw1, hw_zero, hwm_rem]
      exact .botE _ (succ_ne_zero (le_antisymm
        (le_congr (.eqRefl _) (hwm_rem.eqSymm.eqTrans hw_zero) hw1) (zero_le _)))
    · exact ipra_fact [hj_le_K, hge] => le_antisymm hj_le_K hge
  have hK_dvd_phi : dvd K (phi m) ∈ theory M x := by
    ipra_derive [hj_eq_K, hj_dvd_phi]
    exact (congrAp2 remF (.eqRefl (phi m)) hj_eq_K).eqSymm.eqTrans hj_dvd_phi
  ipra_derive [hm, hK, hK_dvd_phi]
  have hm_pos := Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)
  have hphi_eq : _ ⊢[PRAAx] phi m ≐ pred m :=
    (AnalyticNumberTheory.Radical.phi_prime hm).eqTrans
      ((congrMonus hm_pos (.eqRefl one)).eqTrans ((succ_monus_succ _ zero).eqTrans (monus_zero _)))
  have hK_pred : _ ⊢[PRAAx] dvd K (pred m) :=
    (congrAp2 remF hphi_eq.eqSymm (.eqRefl K)).eqTrans hK_dvd_phi
  have hm_eq : _ ⊢[PRAAx] m ≐ one + K * quo (pred m) K :=
    hm_pos.eqTrans ((congrSucc (factor_of_dvd hK_pred)).eqTrans (by ipra_ring))
  exact (congrAp2 remF hm_eq (.eqRefl K)).eqTrans
    (rem_add_mul one K (quo (pred m) K))

/-- Unconditional Frobenius congruence `rem m K ≐ rem one K` on any `OrderProgram`
carrying an `integralCycle` of order `K ≥ 1`, above `cycleWeightBound U p.d K`. -/
theorem rem_eq_one_of_integralCycle {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U K : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcyc : integralCycle p.E p.e U p.d K ∈ theory M x)
    (hbound : lt (cycleWeightBound U p.d K) m ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x := by
  refine rem_eq_one_of_cycle_witnesses p ord hm pk hdeg hK
    (ipra_fact [hcyc] => hcyc.andE₁)
    (ipra_fact [hcyc] => hcyc.andE₂.andE₁)
    (ipra_fact [hcyc] => hcyc.andE₂.andE₂.andE₁) ?_
  intro j hj1 hjK
  let A_j := matSub (power U p.d j) (identityMat p.d) p.d p.d
  have hnz : nonzero (determinant A_j p.d) ∈ theory M x := by
    ipra_derive [hcyc, hj1, hjK]
    exact RationalCyclicAction.freePowers_at hcyc.andE₂.andE₂.andE₂ hj1 hjK
  have iA : integerRect A_j p.d p.d ∈ theory M x := by
    ipra_derive [hcyc]
    exact integer_sub_w101 (integer_power j hcyc.andE₂.andE₁) (integer_identity p.d)
  refine ⟨adj A_j p.d, weight A_j p.d,
    ipra_fact [iA, hnz] => RationalIntegralAdjugate.integral iA hnz,
    ipra_fact [hnz] => one_le_weight_of_nonzero hnz,
    ipra_fact [hjK, hbound] => lt_of_le_of_lt (weight_sub_le_cycleWeightBound hjK) hbound,
    ipra_fact [iA, hnz] => RationalIntegralAdjugate.right iA hnz⟩

/-- Unconditional Frobenius congruence `rem m K ≐ rem one K` on any degree-`N`
block-shift extension `p` over `q` carrying a base `integralCycle q.E q.e U q.d K`,
using only the base cutoff `cycleWeightBound U q.d K < m`. -/
theorem rem_eq_one_of_blockShift_integralCycle {M : PRAModel} {x : M.V}
    (p q : OrderProgram) {B N T m U K : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d K ∈ theory M x)
    (hbound : lt (cycleWeightBound U q.d K) m ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x := by
  let y := algCoords U q.e q.d
  let Up := regRep p.E p.d (matMul (inclusion N q.d) y p.d q.d one)
  have hUp_eq : matEq Up (matKron (identityMat N) U N N q.d q.d) p.d p.d ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN, dim, htab, hcyc]
    have h1 := blockShift_firstBlock_regular y hN ord_q.andE₂.andE₂.andE₂.andE₂ dim
      ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab
    exact matEq_trans h1 (by
      ipra_rw [dim] using [subst_matEq, subst_matKron, subst_identityMat]
      exact matKron_congr_matEq (matEq_refl (identityMat N) N N) (matEq_symm hcyc.andE₁))
  have hUp_reg : inRegAlg p.E p.e p.d Up ∈ theory M x := by
    ipra_derive [ord_p]
    exact inRegAlg_regRep p.E p.e p.d _ ord_p.andE₁.andE₁.andE₁
  have hUp_int : integerRect Up p.d p.d ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN, dim, hcyc]
    have iy := integer_mul hcyc.andE₂.andE₁ ord_q.andE₂.andE₂.andE₁
    have iinc := inclusion_integer hN dim
    exact integer_regular ord_p.andE₂.andE₁ (integer_mul iinc iy)
  have hpow_kron (k : PTm 1) :
      matEq (power Up p.d k) (matKron (identityMat N) (power U q.d k) N N q.d q.d) p.d p.d
        ∈ theory M x := by
    ipra_derive [hUp_eq, dim]
    have h1 := power_of_matEq k hUp_eq
    refine matEq_trans h1 ?_
    ipra_rw [dim] using [subst_matEq, subst_power, subst_matKron, subst_identityMat]
    exact matEq_trans (power_matKron (identityMat N) U N q.d k)
      (matKron_congr_matEq (power_id_w101 N k) (matEq_refl (power U q.d k) q.d q.d))
  have hUp_per : matEq (power Up p.d K) (identityMat p.d) p.d p.d ∈ theory M x := by
    have hk := hpow_kron K
    ipra_derive [hk, dim, hcyc]
    have hper_kron := matEq_trans
      (matKron_congr_matEq (matEq_refl (identityMat N) N N) hcyc.andE₂.andE₂.andE₁)
      (matKron_id N q.d)
    refine matEq_trans hk ?_
    ipra_rw [dim] using [subst_matEq, subst_matKron, subst_identityMat]
    exact hper_kron
  refine rem_eq_one_of_cycle_witnesses p ord_p hm pk hdeg hK hUp_reg hUp_int hUp_per ?_
  intro j hj1 hjK
  let A_j := matSub (power U q.d j) (identityMat q.d) q.d q.d
  have hnz : nonzero (determinant A_j q.d) ∈ theory M x := by
    ipra_derive [hcyc, hj1, hjK]
    exact RationalCyclicAction.freePowers_at hcyc.andE₂.andE₂.andE₂ hj1 hjK
  have iA : integerRect A_j q.d q.d ∈ theory M x := by
    ipra_derive [hcyc]
    exact integer_sub_w101 (integer_power j hcyc.andE₂.andE₁) (integer_identity q.d)
  have iR_q : integerRect (adj A_j q.d) q.d q.d ∈ theory M x :=
    ipra_fact [iA, hnz] => RationalIntegralAdjugate.integral iA hnz
  let R_p := matKron (identityMat N) (adj A_j q.d) N N q.d q.d
  have iR_p : integerRect R_p p.d p.d ∈ theory M x := by
    ipra_derive [dim, iR_q]
    have h := integer_kron (integer_identity N) iR_q
    ipra_rw [dim] using [subst_integerRect]
    exact h
  have hmul_eq : matEq (matMul (matSub (power Up p.d j) (identityMat p.d) p.d p.d) R_p p.d p.d p.d)
      (scaleMat (natCode (weight A_j q.d)) (identityMat p.d) p.d p.d) p.d p.d ∈ theory M x := by
    have hk := hpow_kron j
    have hright : matEq (matMul A_j (adj A_j q.d) q.d q.d q.d)
        (scaleMat (natCode (weight A_j q.d)) (identityMat q.d) q.d q.d) q.d q.d ∈ theory M x :=
      ipra_fact [iA, hnz] => RationalIntegralAdjugate.right iA hnz
    ipra_derive [hk, dim, hright]
    refine matEq_trans
      (matMul_congr_left R_p p.d p.d p.d (matSub_congr_matEq hk (matEq_refl (identityMat p.d) p.d p.d))) ?_
    ipra_rw [dim] using [subst_matEq, subst_matMul, subst_matSub, subst_matKron, subst_scaleMat, subst_identityMat]
    exact ipra_chain matEq_trans [
      matMul_congr_left R_p (N * q.d) (N * q.d) (N * q.d)
        (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (matKron_id N q.d))),
      matMul_congr_left R_p (N * q.d) (N * q.d) (N * q.d)
        (matEq_symm (matKron_sub_right (identityMat N) (power U q.d j) (identityMat q.d) N N q.d q.d)),
      RationalKroneckerProduct.matMul_matKron (identityMat N) A_j (identityMat N) (adj A_j q.d)
        N N N q.d q.d q.d,
      matKron_congr_matEq (matMul_id_left (identityMat N) N N) hright,
      matKron_scale_right (natCode (weight A_j q.d)) (identityMat N) (identityMat q.d) N N q.d q.d,
      scaleMat_congr_matEq (rationalEq_refl _) (matKron_id N q.d)]
  exact ⟨R_p, weight A_j q.d, iR_p,
    ipra_fact [hnz] => one_le_weight_of_nonzero hnz,
    ipra_fact [hjK, hbound] => lt_of_le_of_lt (weight_sub_le_cycleWeightBound hjK) hbound,
    hmul_eq⟩

end IntegralCycleFrobenius

-- ============================================================================
-- Section 3: Conductor specializations & htag_one-free Wave 100 corollaries
-- ============================================================================

section ConductorFrobeniusSpecializations

/-- Unconditional degree-1 Frobenius congruence `gcd r m ≐ one ∧ rem m r ≐ rem one r`
on `(cyclotomicOrder L).enlarged` for every divisor `r ∣ L` (`1 ≤ r`) above the
explicit cutoff `cycleWeightBound (primitiveAction L L) (phi L) L`. -/
theorem Conductor.cyclotomicOrder_frob_mod_one {M : PRAModel} {x : M.V} {L r T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (pk : PrimeKernel M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (cyclotomicOrder L).enlarged.E
      (identityMat (cyclotomicOrder L).enlarged.d) (cyclotomicOrder L).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hbound : lt (cycleWeightBound (primitiveAction L L) (phi L) L) m ∈ theory M x) :
    (gcd r m ≐ one) ∈ theory M x ∧ (rem m r ≐ rem one r) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_q := c.cyclotomic_order
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  have hremL := rem_eq_one_of_integralCycle (cyclotomicOrder L) ord_q hm pk hdeg hL cyc hbound
  have hremr := ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_rem_one hrL hremL
  have hcop := ipra_fact [hr1, hm, hremr] =>
    gcd_one_of_rem_one hr1 (le_trans Common.one_le_two hm.andE₁) hremr
  exact ⟨hcop, hremr⟩

/-- Unconditional degree-1 Frobenius congruence `gcd r m ≐ one ∧ rem m r ≐ rem one r`
on `(radicalOrder N L A).enlarged` for ANY `N ≥ 1`, ANY integral `A`, and every
divisor `r ∣ L` (`1 ≤ r`) above `cycleWeightBound (primitiveAction L L) (phi L) L`. -/
theorem Conductor.radicalOrder_frob_mod_one {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig r T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvdN : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (pk : PrimeKernel M x (radicalOrder N L A).enlarged.E (radicalOrder N L A).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (radicalOrder N L A).enlarged.E
      (identityMat (radicalOrder N L A).enlarged.d) (radicalOrder N L A).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hbound : lt (cycleWeightBound (primitiveAction L L) (phi L) L) m ∈ theory M x) :
    (gcd r m ≐ one) ∈ theory M x ∧ (rem m r ≐ rem one r) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_p := c.radicalOrder_orderData hL3 hdvdN hN fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow
  have ord_q := c.cyclotomic_order
  have htab : isBlockShiftTable (radicalOrder N L A).E (cyclotomicOrder L).E (op L A)
      N (cyclotomicOrder L).d (radicalOrder N L A).d ∈ theory M x :=
    ipra_fact [hL] => PrimeDigitCharge.radicalOrder_isBlockShiftTable N L A hL
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  have hremL := rem_eq_one_of_blockShift_integralCycle (radicalOrder N L A) (cyclotomicOrder L)
    ord_p ord_q hN (of_derivation .nil (.eqRefl (N * phi L))) htab hm pk hdeg hL cyc hbound
  have hremr := ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_rem_one hrL hremL
  have hcop := ipra_fact [hr1, hm, hremr] =>
    gcd_one_of_rem_one hr1 (le_trans Common.one_le_two hm.andE₁) hremr
  exact ⟨hcop, hremr⟩

/-- `htag_one`-free `EulerProjection` for `radicalOrder N L A` over `cyclotomicOrder L`
at `F₀ := modResidueTag r` for every divisor `r ∣ L` (`1 ≤ r`). -/
theorem Conductor.radicalOrder_eulerProjection_modResidueTag
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    let B₀ := cycleWeightBound (primitiveAction L L) (phi L) L
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N :=
  c.radicalOrder_eulerProjection hL3 hdvd hN fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow pres_q t hr fun pk hm hdeg hge => by
      have hbound := ipra_fact [hge] => lt_of_two_add_le hge
      have ⟨hcop, hrem⟩ := c.radicalOrder_frob_mod_one hL3 hdvd hN fldΩ hr_a hA_int hA_det
        hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hbound
      exact ⟨hcop, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩

/-- `htag_one`-free unimodular residue-tag orbit locking for `radicalOrder N L A`
over `cyclotomicOrder L` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`). -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_modResidueTag
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  exact c.radicalOrder_unimodular_orbit_locks_residueTag (B₀ := cycleWeightBound (primitiveAction L L) (phi L) L)
    hL3 hdvd hN2 fldΩ hr_a hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow iinv pres_q t hr
    (fun pk hm hdeg hge => by
      have hbound := ipra_fact [hge] => lt_of_two_add_le hge
      have ⟨hcop, hrem⟩ := c.radicalOrder_frob_mod_one hL3 hdvd hN fldΩ hr_a hA_int hA_det
        hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hbound
      exact ⟨hcop, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩)
    ha hb

/-- `htag_one`-free coprime-auxiliary residue-tag orbit locking for `radicalOrder N L A`
over `cyclotomicOrder L` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`). -/
theorem Conductor.radicalOrder_coprime_orbit_locks_modResidueTag
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig α₂ δ₂ q₂ k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  exact c.radicalOrder_coprime_orbit_locks_residueTag (B₀ := cycleWeightBound (primitiveAction L L) (phi L) L)
    hL3 hdvd hN2 fldΩ hr_a hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow
    hq₂ hcop iα₂ iδ₂ hval₂ pres_q t hr
    (fun pk hm hdeg hge => by
      have hbound := ipra_fact [hge] => lt_of_two_add_le hge
      have ⟨hcop', hrem⟩ := c.radicalOrder_frob_mod_one hL3 hdvd hN fldΩ hr_a hA_int hA_det
        hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hbound
      exact ⟨hcop', by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩)
    ha hb

end ConductorFrobeniusSpecializations

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
