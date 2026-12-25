import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.IntegralCycleDegreeOneFrobenius

/-! # Unconditional $N$-th power-residue splitting on enlarged degree-1 kernels

Builds directly on `IntegralCycleDegreeOneFrobenius` (`+0` new transitive
ancestors, `0` `GRH/` imports) to prove Euler's $N$-th power-residue law
`rem (pw a₀ (quo (pred m) N)) m ≐ rem one m` at every degree-1 prime kernel
`(T, m)` of `p.enlarged` unconditionally above an explicit primitive-recursive
cutoff:

1. **Section 1 (`EnlargedKummerPowerResidueCriterion`)**:
   - `overEval_nthPower_eq_rem`: if `Y` is integral in `p` and
     `algCoords ((regRep p.E p.d Y)^N) p.e p.d ≈ natCode a₀ · p.e`, then the
     composite residue evaluation `ω := kernelEval ... (embedOver p Y)` satisfies
     `rem (pw ω N) m ≐ rem a₀ m`.
   - `dvd_pred_of_rem_eq_one`: `1 ≤ m` and `rem m N ≐ rem one N` imply
     `dvd N (pred m)` and `N * quo (pred m) N ≐ pred m`.
   - `euler_nthPower_residue_of_enlarged_root`: combines `overEval_nthPower_eq_rem`,
     `dvd_pred_of_rem_eq_one`, and Fermat's Little Theorem to prove
     `rem (pw a₀ (quo (pred m) N)) m ≐ rem one m` and the corresponding
     `powerResidueTag` identity.
2. **Section 2 (`BlockShiftScalarRadicandSplitting`)**:
   - `blockShiftGenerator N h d e₀ := matMul (block N h one) e₀ d h one`.
   - `blockShiftGenerator_integer`, `blockShiftGenerator_power_unit`, and
     `blockShiftGenerator_nthPower_scalar` (only needing the first column
     `B · e_q ≈ natCode a₀ · e_q`).
   - `blockShift_joint_frob_and_nthPower_residue`: combines Wave 101's
     `rem_eq_one_of_blockShift_integralCycle` with Section 1 to conclude BOTH
     `rem m K ≐ rem one K` AND `rem (pw a₀ (quo (pred m) N)) m ≐ rem one m`
     above `a₀ + cycleWeightBound U q.d K`.
3. **Section 3 (`ConductorRadicalJointSplitting`)**:
   - `radicalOrder_unit_eq_inclusion`.
   - `Conductor.radicalOrder_joint_frob_and_nthPower_residue`: unconditional
     joint Frobenius congruence `rem m L ≐ rem one L` (and `rem m N ≐ rem one N`),
     coprimality `gcd a₀ m ≐ one`, and $N$-th power-residue splitting
     `rem (pw a₀ (quo (pred m) N)) m ≐ rem one m` on `(radicalOrder N L A).enlarged`
     whenever `op L A · stdCol (phi L) zero ≈ natCode a₀ · stdCol (phi L) zero`
     and `a₀ + cycleWeightBound (primitiveAction L L) (phi L) L < m`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn (lastPower op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor subst_factor)
open LeanProofs.IPRA.Analysis.RationalBlockShift (step_at)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matAdd zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode (code latticeCoords subst_code subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (integralCycle power power_of_matEq power_succ power_zero subst_power)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalFirstBlock
  (block inclusion subst_block subst_inclusion)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_identity integer_kron integer_mul integer_power integer_regular
   subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalLatticeBox (integer_column)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul isCommRatAlg isRatAlg_leftUnit regRep stdCol subst_algCoords subst_regRep
   subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (order_dvd_totient phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (pow_of_order_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockShift_regRep_block embedOver embedOver_mul embedOver_scale embedOver_spec
   inclusion_stdCol_zero inst2_powerResidueTag isBlockShiftTable
   kernelEval kernelEval_eq_rem_of_code kernelEval_mul kernelEval_natScalar
   kernelEval_spec kernelEval_unit powerResidueTag radicalOrder_isBlockShiftTable
   rectKrylov scalarCodeMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Division
  (div_mod_of_lt rem_add_mul rem_idempotent rem_mul_congr_all rem_rem_of_factor)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedPreimage subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: General Kummer N-th power-residue criterion on p.enlarged
-- ============================================================================

section EnlargedKummerPowerResidueCriterion

private def overEvalW102 (p : OrderProgram) (T m X : PTm 1) : PTm 1 :=
  kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p X)

private def overEvalTermW102 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) : PTm 2 :=
  let K := idealKernel (Syn.shift p.enlarged.E) (identityMat (Syn.shift p.d))
    (Syn.shift p.d) (Syn.shift T) (Syn.shift m)
  let emb := latticeCoords (Syn.shift p.basis) (Syn.shift p.d)
    (scaleMat (natCode (Syn.shift p.denom)) col (Syn.shift p.d) one)
  boundedPreimage scalarCodeMap (Syn.shift m)
    (pairT K (pairT (Syn.shift p.d) (Syn.shift p.enlarged.e))) (code K (Syn.shift p.d) emb)

private theorem subst_overEvalTermW102 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) (t : PTm 1) :
    Syn.subst (Syn.inst t) (overEvalTermW102 p T m col) =
      overEvalW102 p T m (Syn.subst (Syn.inst t) col) := by
  simp only [overEvalTermW102, overEvalW102, kernelEval, embedOver,
    subst_boundedPreimage, subst_code, subst_latticeCoords, subst_scaleMat, subst_natCode,
    subst_idealKernel, subst_identityMat, subst_pairT, InductTactics.subst_one,
    Syn.subst_inst_shift]

private theorem kernelEval_congr_w102 {M : PRAModel} {x : M.V} {F u d D_F T m X Y : PTm 1}
    (ordF : orderData F u d D_F ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (heq : matEq X Y d one ∈ theory M x) :
    (kernelEval F u d T m X ≐ kernelEval F u d T m Y) ∈ theory M x := by
  have spY := kernelEval_spec ordF hm pk hdeg iy
  have hcode : (code (idealKernel F (identityMat d) d T m) d X ≐
      code (idealKernel F (identityMat d) d T m) d
        (scaleMat (natCode (kernelEval F u d T m Y)) u d one)) ∈ theory M x := by
    ipra_derive [ordF, hm, it := pk.integral, ix, iy, heq, hcY := spY.2]
    have hK := kernel_full ordF (order_ideal ordF) it (le_of_lt hm.andE₁)
    have hcd := RationalCosetCode.code_eq_of_difference hK.andE₁ hK.andE₂.andE₁
      ordF.andE₂.andE₂.andE₂.andE₂ ix iy (RationalIntegralBlocks.integer_zero d one)
      (ipra_chain matEq_trans [
        RationalMatrixTraceAndProjectors.matSub_congr_matEq heq (matEq_refl Y d one),
        RationalMatrixTraceAndProjectors.matSub_self Y d one,
        matEq_symm (RationalBlockTriangular.matMul_zero_right d d one
          (idealKernel F (identityMat d) d T m))])
    exact hcd.eqTrans hcY
  have hrem := kernelEval_eq_rem_of_code ordF hm pk hdeg ix hcode
  ipra_derive [hm, hrem, hlt := spY.1]
  exact hrem.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hlt).andE₂

private theorem embedOver_congr_w102 {M : PRAModel} {x : M.V} (p : OrderProgram) {X Y : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (heq : matEq X Y p.d one ∈ theory M x) :
    matEq (embedOver p X) (embedOver p Y) p.d one ∈ theory M x := by
  ipra_derive [ordP, ix, iy, heq]
  ipra_rcases OrderProgram.chosen (p := p) ordP as ⟨a, hch, _⟩
  have bf := stage_full ordP a hch (le_refl p.d)
  exact cancel_left bf.andE₂ (ipra_chain matEq_trans [
    (embedOver_spec ordP ix).andE₂,
    scaleMat_congr_matEq (rationalEq_refl _) heq,
    matEq_symm (embedOver_spec ordP iy).andE₂])

private theorem overEvalW102_power {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m X : PTm 1} (k : PTm 1)
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) :
    (overEvalW102 p T m (algCoords (power (regRep p.E p.d X) p.d k) p.e p.d) ≐
      rem (pw (overEvalW102 p T m X) k) m) ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ordP]; exact OrderProgram.enlarged_data (p := p) ordP
  let L := regRep p.E p.d X
  let ω := overEvalW102 p T m X
  let col : PTm 2 := algCoords (power (Syn.shift L) (Syn.shift p.d) (var 0)) (Syn.shift p.e) (Syn.shift p.d)
  let ψ : Fm PTm 2 := (overEvalTermW102 p T m col ≐ rem (pw (Syn.shift ω) (var 0)) (Syn.shift m))
  have hsub (t : PTm 1) : ψ.subst (Syn.inst t) =
      (overEvalW102 p T m (algCoords (power L p.d t) p.e p.d) ≐ rem (pw ω t) m) := by
    rw [Fm.subst_eq, subst_overEvalTermW102]
    simp only [col, subst_algCoords, subst_power, rem, pw, subst_ap2,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  have hbase : ψ.subst (Syn.inst zero) ∈ theory M x := by
    rw [hsub zero]
    have hu_eq : matEq (algCoords (power L p.d zero) p.e p.d) p.e p.d one ∈ theory M x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_zero L p.d)))
        (matMul_id_left p.e p.d one)
    have i0 : integerRect (algCoords (power L p.d zero) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix]
      exact integer_mul (integer_power zero (integer_regular ordP.andE₂.andE₁ ix)) ordP.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory M x := by
      ipra_derive [ordP]; exact ordP.andE₂.andE₂.andE₁
    have h0 := embedOver_congr_w102 p ordP i0 ie hu_eq
    have ei0 : integerRect (embedOver p (algCoords (power L p.d zero) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, i0]; exact (embedOver_spec ordP i0).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr_w102 ordE hm pk hdeg ei0 eie h0
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hc, h1]
    exact hc.eqTrans (h1.eqTrans
      ((div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂.eqSymm.eqTrans
        (congrAp2 remF (pw_zero ω).eqSymm (.eqRefl m))))
  have hstep : ∀ t : PTm 1, ψ.subst (Syn.inst t) ∈ theory M x → ψ.subst (Syn.inst (succ t)) ∈ theory M x := by
    intro t ht
    rw [hsub t] at ht
    rw [hsub (succ t)]
    have it : integerRect (algCoords (power L p.d t) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix]
      exact integer_mul (integer_power t (integer_regular ordP.andE₂.andE₁ ix)) ordP.andE₂.andE₂.andE₁
    have ist : integerRect (algCoords (power L p.d (succ t)) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix]
      exact integer_mul (integer_power (succ t) (integer_regular ordP.andE₂.andE₁ ix)) ordP.andE₂.andE₂.andE₁
    have ipr : integerRect (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix, it]; exact integer_product ordP.andE₂.andE₁ ix it
    have hstep_eq : matEq (algCoords (power L p.d (succ t)) p.e p.d)
        (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive []
      exact ipra_chain matEq_trans [
        matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_succ L p.d t)),
        matMul_assoc L (power L p.d t) p.e p.d p.d p.d one]
    have hemb : matEq (embedOver p (algCoords (power L p.d (succ t)) p.e p.d))
        (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power L p.d t) p.e p.d)))
        p.d one ∈ theory M x := by
      have h1 := embedOver_congr_w102 p ordP ist ipr hstep_eq
      have h2 : matEq (embedOver p (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)))
          (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power L p.d t) p.e p.d)))
          p.d one ∈ theory M x := by
        ipra_derive [ordP, ix, it]; exact embedOver_mul ordP ix it
      ipra_derive [h1, h2]; exact matEq_trans h1 h2
    have eist : integerRect (embedOver p (algCoords (power L p.d (succ t)) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, ist]; exact (embedOver_spec ordP ist).andE₁
    have eiX : integerRect (embedOver p X) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix]; exact (embedOver_spec ordP ix).andE₁
    have eit : integerRect (embedOver p (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, it]; exact (embedOver_spec ordP it).andE₁
    have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p X)
        (embedOver p (algCoords (power L p.d t) p.e p.d))) p.d one ∈ theory M x := by
      ipra_derive [ordE, eiX, eit]; exact integer_product ordE.andE₂.andE₁ eiX eit
    have hc := kernelEval_congr_w102 ordE hm pk hdeg eist eipr hemb
    have hm_ev := kernelEval_mul ordE hm pk hdeg eiX eit
    ipra_derive [hm, hc, hm_ev, ht]
    have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
    have hrem_t := (congrAp2 remF ht (.eqRefl m)).eqTrans (rem_idempotent hm_pos)
    exact hc.eqTrans (hm_ev.eqTrans
      ((rem_mul_congr_all (.eqRefl (rem ω m)) hrem_t).eqTrans
        (congrAp2 remF ((mul_comm ω (pw ω t)).eqTrans (pw_succ ω t).eqSymm) (.eqRefl m))))
  have hres := term_induction M x ψ trivial hbase hstep k
  rwa [hsub k] at hres

private theorem rem_pw_congr {n : ℕ} {Γ : List (Fm PTm n)} {a b m : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] rem a m ≐ rem b m) :
    Γ ⊢[PRAAx] rem (pw a k) m ≐ rem (pw b k) m := by
  ipra_binduct k
  · exact congrAp2 remF ((pw_zero a).eqTrans (pw_zero b).eqSymm) (.eqRefl m)
  · ipra_step [ih] with [h]
    ipra_scope j sh Δ
    exact (congrAp2 remF (pw_succ (sh a) j) (.eqRefl (sh m))).eqTrans
      ((rem_mul_congr_all ih h).eqTrans
        (congrAp2 remF (pw_succ (sh b) j).eqSymm (.eqRefl (sh m))))

private theorem pw_pw_mul_w102 {n : ℕ} {Γ : List (Fm PTm n)} (y a b : PTm n) :
    Γ ⊢[PRAAx] pw (pw y a) b ≐ pw y (a * b) := by
  ipra_binduct b
  · exact (pw_zero _).eqTrans
      ((pw_zero y).eqSymm.eqTrans (congrAp2 powF (mul_zero a).eqSymm (.eqRefl y)))
  · ipra_step [ih]
    ipra_scope j sh Δ
    have h1 : Δ ⊢[PRAAx] pw (pw (sh y) (sh a)) (succ j) ≐
        pw (sh y) (sh a * j) * pw (sh y) (sh a) :=
      (pw_succ (pw (sh y) (sh a)) j).eqTrans (congrMul ih (.eqRefl _))
    have h2 : Δ ⊢[PRAAx] pw (sh y) (sh a * j) * pw (sh y) (sh a) ≐
        pw (sh y) (sh a * succ j) :=
      (pw_add (sh y) (sh a * j) (sh a)).eqSymm.eqTrans
        (congrAp2 powF
          (by ipra_ring : Δ ⊢[PRAAx] sh a * j + sh a ≐ sh a * succ j)
          (.eqRefl (sh y)))
    exact h1.eqTrans h2

private theorem pw_one_base_w102 {n : ℕ} {Γ : List (Fm PTm n)} (e : PTm n) :
    Γ ⊢[PRAAx] pw (one : PTm n) e ≐ one := by
  ipra_binduct e
  · exact pw_zero one
  · ipra_step [ih]
    exact (pw_succ one _).eqTrans ((congrMul ih (.eqRefl one)).eqTrans (one_mul one))

private theorem gcd_one_of_pow_rem_coprime {n : ℕ} {Γ : List (Fm PTm n)} {y a₀ m N : PTm n}
    (hm : Γ ⊢[PRAAx] prime m)
    (hN : Γ ⊢[PRAAx] le one N)
    (hcop : Γ ⊢[PRAAx] gcd a₀ m ≐ one)
    (hpow : Γ ⊢[PRAAx] rem (pw y N) m ≐ rem a₀ m) :
    Γ ⊢[PRAAx] gcd y m ≐ one := by
  have hm1 : Γ ⊢[PRAAx] le one m := le_trans Common.one_le_two hm.andE₁
  have hg := Gcd.gcd_dvd_all (Γ := Γ) y m
  refine .orE (zero_or_succ (gcd y m)) ?_ ?_
  · have hm0 := (Division.rem_by_zero m).eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₂)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hm0 hm1.wk) (zero_le _)))
  · refine .orE (zero_or_succ (pred (gcd y m))) ?_ ?_
    · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
    · let Δ2 := (pred (gcd y m) ≐ succ (pred (pred (gcd y m)))) ::
        (gcd y m ≐ succ (pred (gcd y m))) :: Γ
      have h2g : Δ2 ⊢[PRAAx] le two (gcd y m) :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hgm : Δ2 ⊢[PRAAx] gcd y m ≐ m := prime_eq_of_dvd hm.wk.wk h2g hg.wk.wk.andE₂
      have hm_dvd_y : Δ2 ⊢[PRAAx] rem y m ≐ zero :=
        (congrAp2 remF (.eqRefl y) hgm.eqSymm).eqTrans hg.wk.wk.andE₁
      have hk : Δ2 ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le hN.wk.wk
      have h0_pow : Δ2 ⊢[PRAAx] rem (pw y N) m ≐ zero :=
        (congrAp2 remF ((Combinatorics.BinomialTheorem.congrPw (.eqRefl y) hk).eqTrans
          (pw_succ y _)) (.eqRefl m)).eqTrans
          ((rem_mul_congr_all (.eqRefl _) (hm_dvd_y.eqTrans (rem_zero m).eqSymm)).eqTrans
            ((congrAp2 remF (mul_zero _) (.eqRefl m)).eqTrans (rem_zero m)))
      have hm_dvd_a : Δ2 ⊢[PRAAx] dvd m a₀ := hpow.wk.wk.eqSymm.eqTrans h0_pow
      have hm_dvd_1 : Δ2 ⊢[PRAAx] dvd m one :=
        dvd_congr hcop.wk.wk (gcd_greatest_of_dvd hm_dvd_a (dvd_refl m))
      have hm_le_1 : Δ2 ⊢[PRAAx] le m one :=
        dvd_le_of_pos hm_dvd_1 (Common.pos_of_one_le (le_refl one))
      exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hm_le_1 hm.wk.wk.andE₁))

/-- Coprimality `gcd a₀ m ≐ one` for any `1 ≤ a₀ < m` and prime `m`. -/
theorem coprime_of_pos_lt_prime {n : ℕ} {Γ : List (Fm PTm n)} {a₀ m : PTm n}
    (hm : Γ ⊢[PRAAx] prime m) (ha₀ : Γ ⊢[PRAAx] le one a₀) (hlt : Γ ⊢[PRAAx] lt a₀ m) :
    Γ ⊢[PRAAx] gcd a₀ m ≐ one := by
  have hm1 : Γ ⊢[PRAAx] le one m := le_trans Common.one_le_two hm.andE₁
  have hg := Gcd.gcd_dvd_all (Γ := Γ) a₀ m
  refine .orE (zero_or_succ (gcd a₀ m)) ?_ ?_
  · have hm0 := (Division.rem_by_zero m).eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₂)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hm0 hm1.wk) (zero_le _)))
  · refine .orE (zero_or_succ (pred (gcd a₀ m))) ?_ ?_
    · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
    · let Δ2 := (pred (gcd a₀ m) ≐ succ (pred (pred (gcd a₀ m)))) ::
        (gcd a₀ m ≐ succ (pred (gcd a₀ m))) :: Γ
      have h2g : Δ2 ⊢[PRAAx] le two (gcd a₀ m) :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hgm : Δ2 ⊢[PRAAx] gcd a₀ m ≐ m := prime_eq_of_dvd hm.wk.wk h2g hg.wk.wk.andE₂
      have hm_dvd_a : Δ2 ⊢[PRAAx] dvd m a₀ :=
        (congrAp2 remF (.eqRefl a₀) hgm.eqSymm).eqTrans hg.wk.wk.andE₁
      have hle : Δ2 ⊢[PRAAx] le m a₀ := dvd_le_of_pos hm_dvd_a (Common.pos_of_one_le ha₀.wk.wk)
      exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hle hlt.wk.wk))

/-- Evaluating `Y` with `algCoords ((regRep p.E p.d Y)^N) p.e p.d ≈ natCode a₀ · p.e`
at a degree-1 prime kernel `(T, m)` of `p.enlarged` yields `rem (pw ω N) m ≐ rem a₀ m`. -/
theorem overEval_nthPower_eq_rem {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m Y a₀ N : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (iY : integerRect Y p.d one ∈ theory M x)
    (hroot : matEq (algCoords (power (regRep p.E p.d Y) p.d N) p.e p.d)
      (scaleMat (natCode a₀) p.e p.d one) p.d one ∈ theory M x) :
    (rem (pw (kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p Y)) N) m ≐ rem a₀ m)
      ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ordP]; exact OrderProgram.enlarged_data (p := p) ordP
  have hpow := overEvalW102_power p N ordP hm pk hdeg iY
  have iL : integerRect (algCoords (power (regRep p.E p.d Y) p.d N) p.e p.d) p.d one ∈ theory M x := by
    ipra_derive [ordP, iY]
    exact integer_mul (integer_power N (integer_regular ordP.andE₂.andE₁ iY)) ordP.andE₂.andE₂.andE₁
  have ie : integerRect p.e p.d one ∈ theory M x := by
    ipra_derive [ordP]; exact ordP.andE₂.andE₂.andE₁
  have iS : integerRect (scaleMat (natCode a₀) p.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ie]; exact RationalImageTransport.integer_scale a₀ ie
  have hemb1 := embedOver_congr_w102 p ordP iL iS hroot
  have hemb2 : matEq (embedOver p (scaleMat (natCode a₀) p.e p.d one))
      (scaleMat (natCode a₀) p.enlarged.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ordP, ie]
    exact embedOver_scale a₀ ordP ie
  have hemb : matEq (embedOver p (algCoords (power (regRep p.E p.d Y) p.d N) p.e p.d))
      (scaleMat (natCode a₀) p.enlarged.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [hemb1, hemb2]; exact matEq_trans hemb1 hemb2
  have eiL : integerRect (embedOver p (algCoords (power (regRep p.E p.d Y) p.d N) p.e p.d)) p.d one
      ∈ theory M x := by
    ipra_derive [ordP, iL]; exact (embedOver_spec ordP iL).andE₁
  have eiS : integerRect (scaleMat (natCode a₀) p.enlarged.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ordE]; exact RationalImageTransport.integer_scale a₀ ordE.andE₂.andE₂.andE₁
  have hc := kernelEval_congr_w102 ordE hm pk hdeg eiL eiS hemb
  have hs := kernelEval_natScalar a₀ ordE hm pk hdeg
  ipra_derive [hpow, hc, hs]
  exact hpow.eqSymm.eqTrans (hc.eqTrans hs)

/-- From `1 ≤ m` and `rem m N ≐ rem one N`, conclude `dvd N (pred m)` and
`N * quo (pred m) N ≐ pred m`. -/
theorem dvd_pred_of_rem_eq_one {n : ℕ} {Γ : List (Fm PTm n)} {m N : PTm n}
    (hm1 : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m N ≐ rem one N) :
    Γ ⊢[PRAAx] dvd N (pred m) ⋏ (N * quo (pred m) N ≐ pred m) := by
  have hm_pos : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le hm1
  refine .orE (zero_or_succ N) ?_ ?_
  · have hm_eq1 : ((N ≐ zero) :: Γ) ⊢[PRAAx] m ≐ one :=
      (Division.rem_by_zero m).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans
          (hrem.wk.eqTrans ((congrAp2 remF (.eqRefl one) Prf.hyp0).eqTrans
            (Division.rem_by_zero one))))
    have hp0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] pred m ≐ zero :=
      (congrPred hm_eq1).eqTrans (pred_succ zero)
    have hmul0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] N * quo (pred m) N ≐ pred m :=
      ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)).eqTrans hp0.eqSymm
    have hdvd0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] dvd N (pred m) :=
      (congrAp2 remF hp0 Prf.hyp0).eqTrans (Division.rem_by_zero zero)
    exact .andI hdvd0 hmul0
  · refine .orE (zero_or_succ (pred N)) ?_ ?_
    · let Δ1 := (pred N ≐ zero) :: (N ≐ succ (pred N)) :: Γ
      have hN1 : Δ1 ⊢[PRAAx] N ≐ one := Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      have hdvd1 : Δ1 ⊢[PRAAx] dvd N (pred m) :=
        (congrAp2 remF (.eqRefl (pred m)) hN1).eqTrans (dvd_of_multiple (one_mul (pred m)).eqSymm)
      have hdm : Δ1 ⊢[PRAAx] pred m ≐ N * quo (pred m) N + rem (pred m) N :=
        div_mod_eq (pred m) N
      have hmul1 : Δ1 ⊢[PRAAx] N * quo (pred m) N ≐ pred m :=
        ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hdvd1.eqSymm)).eqTrans hdm.eqSymm
      exact .andI hdvd1 hmul1
    · let Δ2 := (pred N ≐ succ (pred (pred N))) :: (N ≐ succ (pred N)) :: Γ
      have hN2 : Δ2 ⊢[PRAAx] le two N :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have h1N : Δ2 ⊢[PRAAx] rem one N ≐ one :=
        (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hN2)) hN2).andE₂
      have hm_eq : Δ2 ⊢[PRAAx] pred m + one ≐ N * quo m N + one :=
        ((add_succ (pred m) zero).eqTrans (congrSucc (add_zero (pred m)))).eqTrans
          (hm_pos.wk.wk.eqSymm.eqTrans
            ((div_mod_eq m N).eqTrans
              (congrAdd (.eqRefl (N * quo m N)) (hrem.wk.wk.eqTrans h1N))))
      have hpred_eq : Δ2 ⊢[PRAAx] pred m ≐ N * quo m N := by
        ipra_lc (natEq hm_eq)
      have hdvdN : Δ2 ⊢[PRAAx] dvd N (pred m) :=
        dvd_of_multiple hpred_eq
      have hdm : Δ2 ⊢[PRAAx] pred m ≐ N * quo (pred m) N + rem (pred m) N :=
        div_mod_eq (pred m) N
      have hmulN : Δ2 ⊢[PRAAx] N * quo (pred m) N ≐ pred m :=
        ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hdvdN.eqSymm)).eqTrans hdm.eqSymm
      exact .andI hdvdN hmulN

/-- Unconditional Euler $N$-th power-residue criterion on degree-1 prime kernels
of `p.enlarged`. -/
theorem euler_nthPower_residue_of_enlarged_root {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m Y a₀ N : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (hcop : (gcd a₀ m ≐ one) ∈ theory M x)
    (iY : integerRect Y p.d one ∈ theory M x)
    (hroot : matEq (algCoords (power (regRep p.E p.d Y) p.d N) p.e p.d)
      (scaleMat (natCode a₀) p.e p.d one) p.d one ∈ theory M x)
    (hfrobN : (rem m N ≐ rem one N) ∈ theory M x) :
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory M x ∧
    (inst2 (powerResidueTag m (quo (pred m) N)) a₀ (var 0) ≐
      inst2 (powerResidueTag m (quo (pred m) N)) one (var 0)) ∈ theory M x := by
  let y := kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p Y)
  let e := quo (pred m) N
  have hpow := overEval_nthPower_eq_rem p ordP hm pk hdeg iY hroot
  have hrem_a : (rem (pw a₀ e) m ≐ rem one m) ∈ theory M x := by
    ipra_derive [hm, hN, hcop, hpow, hfrobN]
    have hm1 := le_trans Common.one_le_two hm.andE₁
    have hm_pos := Common.pos_of_one_le hm1
    have hcop_y : _ ⊢[PRAAx] gcd y m ≐ one :=
      gcd_one_of_pow_rem_coprime hm hN hcop hpow
    have hNe : _ ⊢[PRAAx] N * e ≐ pred m :=
      (dvd_pred_of_rem_eq_one hm1 hfrobN).andE₂
    have hphi_eq : _ ⊢[PRAAx] phi m ≐ pred m :=
      (AnalyticNumberTheory.Radical.phi_prime hm).eqTrans
        ((congrMonus hm_pos (.eqRefl one)).eqTrans
          ((succ_monus_succ (pred m) zero).eqTrans (monus_zero _)))
    have hd_pred : _ ⊢[PRAAx] dvd (AnalyticNumberTheory.Order.ord y m) (pred m) :=
      (congrAp2 remF hphi_eq.eqSymm (.eqRefl _)).eqTrans (order_dvd_totient hcop_y hm_pos)
    have hflt : _ ⊢[PRAAx] rem (pw y (pred m)) m ≐ rem one m :=
      (pow_of_order_dvd hcop_y hm_pos hd_pred)
    have hraise : _ ⊢[PRAAx] rem (pw a₀ e) m ≐ rem (pw y (pred m)) m :=
      (rem_pw_congr e hpow.eqSymm).eqTrans
        (congrAp2 remF ((pw_pw_mul_w102 y N e).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl y) hNe)) (.eqRefl m))
    exact hraise.eqTrans hflt
  have htag : (inst2 (powerResidueTag m e) a₀ (var 0) ≐
      inst2 (powerResidueTag m e) one (var 0)) ∈ theory M x := by
    rw [inst2_powerResidueTag, inst2_powerResidueTag]
    exact ipra_fact [hrem_a] =>
      hrem_a.eqTrans (congrAp2 remF (pw_one_base_w102 e).eqSymm (.eqRefl m))
  exact ⟨hrem_a, htag⟩

end EnlargedKummerPowerResidueCriterion

-- ============================================================================
-- Section 2: Block-shift scalar-radicand generator & joint splitting
-- ============================================================================

section BlockShiftScalarRadicandSplitting

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Coordinate vector of the canonical radical generator `t` in block `1` of a
degree-`N` block-shift order (`N ≥ 2`). -/
def blockShiftGenerator (N h d e₀ : PTm n) : PTm n :=
  matMul (block N h one) e₀ d h one

ipra_subst blockShiftGenerator [subst_matMul, subst_block]

/-- `blockShiftGenerator N h d e₀` is integral whenever `N ≥ 2`, `h ≥ 1`, `d ≐ N * h`,
and `e₀` is integral. -/
theorem blockShiftGenerator_integer {N h d e₀ : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (_hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h) (ie₀ : Γ ⊢[PRAAx] integerRect e₀ h one) :
    Γ ⊢[PRAAx] integerRect (blockShiftGenerator N h d e₀) d one := by
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  have hb : Γ ⊢[PRAAx] integerRect (block N h one) d h := by
    have hk := integer_kron (RationalLatticeBox.integer_column (j := one) (integer_identity N) h1N)
      (integer_identity h)
    ipra_rw [one_mul h] at hk using [subst_integerRect, subst_matKron, subst_stdCol, subst_identityMat]
    ipra_rw [dim] using [subst_integerRect]
    exact hk
  exact integer_mul hb ie₀

private theorem block_zero_eq_inclusion (N h : PTm n) : block N h zero = inclusion N h := rfl

/-- For any degree-`N` (`N ≥ 2`) block-shift table with wrap carry `B`,
`algCoords ((regRep Ep d (blockShiftGenerator N h d eq))^N) ep d ≈ inclusion(B · eq)`. -/
theorem blockShiftGenerator_power_unit {Ep ep Eq eq B N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d)
    (hep : Γ ⊢[PRAAx] matEq ep (matMul (inclusion N h) eq d h one) d one) :
    Γ ⊢[PRAAx] matEq
      (algCoords (power (regRep Ep d (blockShiftGenerator N h d eq)) d N) ep d)
      (matMul (inclusion N h) (matMul B eq h h one) d h one) d one := by
  let Y := blockShiftGenerator N h d eq
  let T := regRep Ep d Y
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  have hN1 : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two hN2
  have hsh := blockShift_regRep_block eq h1N hh dim halg_p halg_q htab
  have hprefix : ∀ (k : PTm n),
      Γ ⊢[PRAAx] lt k N ⟶
        matEq (matMul (power T d k) ep d d one) (matMul (block N h k) eq d h one) d one := by
    intro k
    ipra_binduct k using [subst_matEq, subst_matMul, subst_power, subst_block]
    · ipra_enter [_h0]
      exact ipra_chain matEq_trans [
        matMul_congr_left ep d d one (matEq_of_eq (power_zero T d)),
        matMul_id_left ep d one,
        show _ ⊢[PRAAx] matEq ep (matMul (block N h zero) eq d h one) d one from hep.wk]
    · ipra_step [ih] with [hsh, hN1, hh, dim, halg_q, h1N] using
        [subst_matEq, subst_matMul, subst_power, subst_block, RationalBlockShift.subst_shifts]
      ipra_enter [hsk] with [ih, hsh, hN1, hh, dim, halg_q] using
        [subst_matEq, subst_matMul, subst_power, subst_block, RationalBlockShift.subst_shifts]
      ipra_scope j sh Δ
      have hj : Δ ⊢[PRAAx] lt j (sh N) := lt_of_le_of_lt (le_of_lt (le_refl (succ j))) hsk
      have hih := ih.impE hj
      have hstep := step_at hsh hj
      unfold RationalBlockShift.step at hstep
      have hdm := div_mod_of_lt (Common.pos_of_one_le hN1)
        (lt_congr (add_comm (one : PTm (n + 1)) j).eqSymm (.eqRefl (sh N))
          (lt_congr ((add_succ j zero).eqTrans (congrSucc (add_zero j))).eqSymm (.eqRefl (sh N)) hsk))
      have hq0 : Δ ⊢[PRAAx] quo (one + j) (sh N) ≐ zero := hdm.andE₁
      have hr_sj : Δ ⊢[PRAAx] rem (one + j) (sh N) ≐ succ j :=
        hdm.andE₂.eqTrans ((add_comm (one : PTm (n + 1)) j).eqTrans
          ((add_succ j zero).eqTrans (congrSucc (add_zero j))))
      ipra_rw [hq0, hr_sj] at hstep using [subst_matEq, subst_matMul, subst_block, subst_factor]
      have hfac := RationalBlockCarry.factor_zero (Γ := Δ) (sh B) (regRep (sh Eq) (sh h) (sh eq)) (sh h)
      have hu := isRatAlg_leftUnit halg_q.andE₁
      exact ipra_chain matEq_trans [
        matMul_congr_left (sh ep) (sh d) (sh d) one (matEq_of_eq (power_succ (sh T) (sh d) j)),
        matMul_assoc (sh T) (power (sh T) (sh d) j) (sh ep) (sh d) (sh d) (sh d) one,
        matMul_congr_right (sh T) (sh d) (sh d) one hih,
        matEq_symm (matMul_assoc (sh T) (block (sh N) (sh h) j) (sh eq) (sh d) (sh d) (sh h) one),
        matMul_congr_left (sh eq) (sh d) (sh h) one (by
          have hst : Δ ⊢[PRAAx] matEq
              (matMul (regRep (sh Ep) (sh d) (matMul (block (sh N) (sh h) one) (sh eq) (sh d) (sh h) one))
                (block (sh N) (sh h) j) (sh d) (sh d) (sh h))
              (matMul (block (sh N) (sh h) (succ j))
                (factor (sh B) (regRep (sh Eq) (sh h) (sh eq)) (sh h) zero) (sh d) (sh h) (sh h))
              (sh d) (sh h) := hstep
          have hTeq : sh T = regRep (sh Ep) (sh d)
              (matMul (block (sh N) (sh h) one) (sh eq) (sh d) (sh h) one) := by
            simp only [T, Y, sh, blockShiftGenerator, Syn.shift, subst_regRep, subst_matMul,
              subst_block, InductTactics.subst_one]
          rw [hTeq]
          exact hst),
        matMul_assoc (block (sh N) (sh h) (succ j)) _ (sh eq) (sh d) (sh h) (sh h) one,
        matMul_congr_right (block (sh N) (sh h) (succ j)) (sh d) (sh h) one (ipra_chain matEq_trans [
          matMul_congr_left (sh eq) (sh h) (sh h) one (matEq_trans hfac hu),
          matMul_id_left (sh eq) (sh h) one])]
  have hN_eq : Γ ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le hN1
  have hpred_lt : Γ ⊢[PRAAx] lt (pred N) N :=
    lt_congr (.eqRefl (pred N)) hN_eq.eqSymm (le_refl (succ (pred N)))
  have hih := (hprefix (pred N)).impE hpred_lt
  have hstep := step_at hsh hpred_lt
  unfold RationalBlockShift.step at hstep
  have h1p : Γ ⊢[PRAAx] one + pred N ≐ N :=
    (add_comm (one : PTm n) (pred N)).eqTrans
      (((add_succ (pred N) zero).eqTrans (congrSucc (add_zero (pred N)))).eqTrans hN_eq.eqSymm)
  have hq1 : Γ ⊢[PRAAx] quo (one + pred N) N ≐ one :=
    (congrAp2 quoF h1p (.eqRefl N)).eqTrans
      (by
        have hdm : Γ ⊢[PRAAx] N ≐ N * quo N N + rem N N := div_mod_eq N N
        have hr0 : Γ ⊢[PRAAx] rem N N ≐ zero := dvd_of_multiple (Common.mul_one_right N).eqSymm
        have hq : Γ ⊢[PRAAx] N * quo N N ≐ N * one :=
          ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hr0.eqSymm)).eqTrans
            (hdm.eqSymm.eqTrans (Common.mul_one_right N).eqSymm)
        exact mul_eq_cancel_at hN_eq hq)
  have hr0 : Γ ⊢[PRAAx] rem (one + pred N) N ≐ zero :=
    (congrAp2 remF h1p (.eqRefl N)).eqTrans (dvd_of_multiple (Common.mul_one_right N).eqSymm)
  ipra_rw [hq1, hr0] at hstep using [subst_matEq, subst_matMul, subst_block, subst_factor]
  have hfac := RationalBlockCarry.factor_one (Γ := Γ) B (regRep Eq h eq) h
  have hu := isRatAlg_leftUnit halg_q.andE₁
  have hpowN : Γ ⊢[PRAAx] matEq (power T d N) (matMul T (power T d (pred N)) d d d) d d := by
    ipra_rw [hN_eq] using [subst_matEq, subst_power, subst_matMul]
    ipra_rw [pred_succ (pred N)] using [subst_matEq, subst_power, subst_matMul]
    exact matEq_of_eq (power_succ T d (pred N))
  exact ipra_chain matEq_trans [
    matMul_congr_left ep d d one hpowN,
    matMul_assoc T (power T d (pred N)) ep d d d one,
    matMul_congr_right T d d one hih,
    matEq_symm (matMul_assoc T (block N h (pred N)) eq d d h one),
    matMul_congr_left eq d h one hstep,
    matMul_assoc (inclusion N h) (factor B (regRep Eq h eq) h one) eq d h h one,
    matMul_congr_right (inclusion N h) d h one (ipra_chain matEq_trans [
      matMul_congr_left eq h h one hfac,
      matMul_assoc B (regRep Eq h eq) eq h h h one,
      matMul_congr_right B h h one (matEq_trans
        (matMul_congr_left eq h h one hu) (matMul_id_left eq h one))])]

/-- Specialization of `blockShiftGenerator_power_unit` when `B · eq ≈ natCode a₀ · eq`. -/
theorem blockShiftGenerator_nthPower_scalar {Ep ep Eq eq B N h d a₀ : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg Ep ep d) (halg_q : Γ ⊢[PRAAx] isCommRatAlg Eq eq h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable Ep Eq B N h d)
    (hep : Γ ⊢[PRAAx] matEq ep (matMul (inclusion N h) eq d h one) d one)
    (hB_col : Γ ⊢[PRAAx] matEq (matMul B eq h h one) (scaleMat (natCode a₀) eq h one) h one) :
    Γ ⊢[PRAAx] matEq
      (algCoords (power (regRep Ep d (blockShiftGenerator N h d eq)) d N) ep d)
      (scaleMat (natCode a₀) ep d one) d one := by
  exact ipra_chain matEq_trans [
    blockShiftGenerator_power_unit hN2 hh dim halg_p halg_q htab hep,
    matMul_congr_right (inclusion N h) d h one hB_col,
    scaleMat_mul_left (natCode a₀) (inclusion N h) eq d h one,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hep)]

/-- Joint unconditional degree-1 Frobenius congruence AND Euler $N$-th power-residue
splitting on any degree-`N` (`N ≥ 2`, `N ∣ K`) block-shift extension `p` over `q`
with scalar-action wrap carry `B · q.e ≈ natCode a₀ · q.e`. -/
theorem blockShift_joint_frob_and_nthPower_residue {M : PRAModel} {x : M.V}
    (p q : OrderProgram) {B N T m U K a₀ : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (hdvdN : dvd N K ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hep : matEq p.e (matMul (inclusion N q.d) q.e p.d q.d one) p.d one ∈ theory M x)
    (ha₀ : le one a₀ ∈ theory M x)
    (hB_col : matEq (matMul B q.e q.d q.d one) (scaleMat (natCode a₀) q.e q.d one) q.d one
      ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d K ∈ theory M x)
    (hbound : lt (a₀ + cycleWeightBound U q.d K) m ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x ∧
    (rem m N ≐ rem one N) ∈ theory M x ∧
    (gcd a₀ m ≐ one) ∈ theory M x ∧
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory M x := by
  have hN1 : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hlt_w : lt (cycleWeightBound U q.d K) m ∈ theory M x :=
    ipra_fact [hbound] => lt_of_le_of_lt (le_add_left (cycleWeightBound U q.d K) a₀) hbound
  have hlt_a : lt a₀ m ∈ theory M x :=
    ipra_fact [hbound] => lt_of_le_of_lt (le_add_right a₀ (cycleWeightBound U q.d K)) hbound
  have hfrobK := rem_eq_one_of_blockShift_integralCycle p q ord_p ord_q hN1 dim htab hm pk hdeg
    hK hcyc hlt_w
  have hfrobN : (rem m N ≐ rem one N) ∈ theory M x :=
    ipra_fact [hdvdN, hfrobK] =>
      (rem_rem_of_factor (factor_of_dvd hdvdN)).eqSymm.eqTrans
        ((congrAp2 remF hfrobK (.eqRefl N)).eqTrans (rem_rem_of_factor (factor_of_dvd hdvdN)))
  have hcop : (gcd a₀ m ≐ one) ∈ theory M x :=
    ipra_fact [hm, ha₀, hlt_a] => coprime_of_pos_lt_prime hm ha₀ hlt_a
  have iY : integerRect (blockShiftGenerator N q.d p.d q.e) p.d one ∈ theory M x := by
    ipra_derive [ord_q, hN2, dim]
    exact blockShiftGenerator_integer hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim ord_q.andE₂.andE₂.andE₁
  have hroot : matEq
      (algCoords (power (regRep p.E p.d (blockShiftGenerator N q.d p.d q.e)) p.d N) p.e p.d)
      (scaleMat (natCode a₀) p.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN2, dim, htab, hep, hB_col]
    exact blockShiftGenerator_nthPower_scalar hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim
      ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab hep hB_col
  have ⟨hres, _⟩ := euler_nthPower_residue_of_enlarged_root p ord_p hm pk hdeg hN1 hcop iY hroot hfrobN
  exact ⟨hfrobK, hfrobN, hcop, hres⟩

end BlockShiftScalarRadicandSplitting

-- ============================================================================
-- Section 3: Conductor specialization for radicalOrder N L A
-- ============================================================================

section ConductorRadicalJointSplitting

/-- The unit vector of `radicalOrder N L A` equals `inclusion N (phi L) · (cyclotomicOrder L).e`. -/
theorem radicalOrder_unit_eq_inclusion {n : ℕ} {Γ : List (Fm PTm n)} {N L : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] matEq (stdCol (N * phi L) zero)
      (matMul (inclusion N (phi L)) (stdCol (phi L) zero) (N * phi L) (phi L) one)
      (N * phi L) one :=
  matEq_symm (inclusion_stdCol_zero hN (phi_positive hL) (.eqRefl (N * phi L)))

/-- Unconditional joint degree-1 Frobenius congruence and Euler $N$-th power-residue
splitting on `(radicalOrder N L A).enlarged` when
`op L A · stdCol (phi L) zero ≈ natCode a₀ · stdCol (phi L) zero` (`1 ≤ a₀`) and
`a₀ + cycleWeightBound (primitiveAction L L) (phi L) L < m`. -/
theorem Conductor.radicalOrder_joint_frob_and_nthPower_residue {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig a₀ T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvdN : dvd N L ∈ theory M x)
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
    (ha₀ : le one a₀ ∈ theory M x)
    (hA_scalar : matEq (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one)
      (scaleMat (natCode a₀) (stdCol (phi L) zero) (phi L) one) (phi L) one ∈ theory M x)
    (pk : PrimeKernel M x (radicalOrder N L A).enlarged.E (radicalOrder N L A).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (radicalOrder N L A).enlarged.E
      (identityMat (radicalOrder N L A).enlarged.d) (radicalOrder N L A).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hbound : lt (a₀ + cycleWeightBound (primitiveAction L L) (phi L) L) m ∈ theory M x) :
    (rem m L ≐ rem one L) ∈ theory M x ∧
    (rem m N ≐ rem one N) ∈ theory M x ∧
    (gcd a₀ m ≐ one) ∈ theory M x ∧
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hN1 : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have ord_q := c.cyclotomic_order
  have ord_p := c.radicalOrder_orderData hL3 hdvdN hN1 fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow
  have htab : isBlockShiftTable (radicalOrder N L A).E (cyclotomicOrder L).E
      (op L A) N (phi L) (N * phi L) ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hep : matEq (radicalOrder N L A).e
      (matMul (inclusion N (phi L)) (cyclotomicOrder L).e (N * phi L) (phi L) one)
      (N * phi L) one ∈ theory M x :=
    ipra_fact [hN1, hL] => radicalOrder_unit_eq_inclusion hN1 hL
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact blockShift_joint_frob_and_nthPower_residue (radicalOrder N L A) (cyclotomicOrder L)
    ord_p ord_q hN2 hdvdN (of_derivation .nil (.eqRefl _)) htab hep ha₀ hA_scalar
    hm pk hdeg hL cyc hbound

end ConductorRadicalJointSplitting

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
