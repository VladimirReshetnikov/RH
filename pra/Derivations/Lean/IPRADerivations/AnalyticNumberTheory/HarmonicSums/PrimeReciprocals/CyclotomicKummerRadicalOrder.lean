import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseOperator
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalAlgebra
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RadicalIntegralOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.BlockShiftKummerIntegralSeparability

/-! # Kummer radical orders, automatic Hilbert 90, and sample-free orbit locking

Connects the computed cyclotomic and radical multiplication tables
`cyclotomicOrder L` and `radicalOrder N L A` (from `RadicalOrderProgram.lean`)
with the 0-GRH block-shift Kummer stack (`BlockShiftKummerInjectivity`,
`BlockShiftKummerLagrangeWitness`, and `BlockShiftKummerIntegralSeparability`):

1. **Section 1 (`CyclotomicRadicalBlockShiftBridge`)**:
   - `radicalMultiplication_isBlockShiftTable` and `radicalOrder_isBlockShiftTable`:
     shows that `multiplication N L A d` is a degree-`N` block-shift table over
     `multiplication one L zero (phi L)` with wrap carry `op L A`.
   - `op_inRegAlg_cyclotomic`: shows that `op L A` lies in the regular algebra
     of the computed cyclotomic table `multiplication one L zero (phi L)`.
2. **Section 2 (`CyclotomicRadicalKummerFieldAndOrderData`)**:
   - `radicalOrder_isRatField_of_base_kummer_twist` and
     `radicalOrder_orderData_of_base_kummer_twist`: derives `isRatField` and
     full `orderData` for `radicalOrder N L A` without any `wf` hypothesis or
     manual `integerRect (op L A)` proof.
   - `radicalOrder_kummer_cyclicInclusion`: builds `CyclicInclusion` for
     `radicalOrder N L A` over `cyclotomicOrder L`.
   - `radicalOrder_kummer_hilbert90`: automatic integral degree-`N` (`N ≥ 2`)
     Hilbert 90 on `(radicalOrder N L A).enlarged` with zero manual Lagrange or
     separability witnesses.
3. **Section 3 (`SampleFreeCyclotomicKummerIndexAndOrbitLocking`)**:
   - `radicalOrder_maximalCyclicQuotient_card_eq_of_separates`: combines
     `RadicalOrderProgram.CyclicInclusion.index_of_computed_radical` with
     `blockShift_maximalCyclicQuotient_card_le` to prove
     `(maximalCyclicQuotient ...).card ≐ N` with zero external Gaussian row tests.
   - `radicalOrder_kummer_unimodular_maximalCyclicQuotient_card_eq` and
     `radicalOrder_kummer_coprime_maximalCyclicQuotient_card_eq`.
   - `radicalOrder_kummer_eulerProjection`,
     `radicalOrder_kummer_unimodular_orbit_locks_residueTag`, and
     `radicalOrder_kummer_coprime_orbit_locks_residueTag`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
  (base_operator basis basis_right_unit basis_shift cyclotomic_algebra multiplication op
   op_commute subst_basis subst_multiplication subst_op)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockShift (subst_shifts)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (zeroMat)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (freePowers integralCycle power)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (twistedWitness)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_of_action matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right sameAction
   subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg regRep regRep_stdCol stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Cyclotomic and radical tables as block-shift tables
-- ============================================================================

section CyclotomicRadicalBlockShiftBridge

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The computed radical multiplication table `multiplication N L A d` is a degree-`N`
block-shift table over the computed cyclotomic table `multiplication one L zero (phi L)`
with wrap carry `op L A`. -/
theorem radicalMultiplication_isBlockShiftTable {N L A d : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (dim : Γ ⊢[PRAAx] d ≐ N * phi L) :
    Γ ⊢[PRAAx] isBlockShiftTable (multiplication N L A d)
      (multiplication one L zero (phi L)) (op L A) N (phi L) d := by
  unfold isBlockShiftTable
  ipra_enter [hi] with [hL, dim] using
    [subst_shifts, subst_entry, subst_multiplication, subst_op, quo, rem, phi,
     InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  ipra_scope i sh Δ
  have hsh := basis_shift (sh A) hL dim hi
  have hrem : Δ ⊢[PRAAx] lt (rem i (phi (sh L))) (phi (sh L)) :=
    (div_mod_at (x := i) (Common.pos_of_one_le (phi_positive hL))).andE₂
  exact shifts_congr_factor (matEq_symm (base_operator hL hrem)) hsh

/-- Specialization of `radicalMultiplication_isBlockShiftTable` to `radicalOrder N L A`
over `cyclotomicOrder L`. -/
theorem radicalOrder_isBlockShiftTable {Γ₁ : List (Fm PTm 1)} (N L A : PTm 1)
    (hL : Γ₁ ⊢[PRAAx] le one L) :
    Γ₁ ⊢[PRAAx] isBlockShiftTable (radicalOrder N L A).E
      (cyclotomicOrder L).E (op L A) N (phi L) (N * phi L) :=
  radicalMultiplication_isBlockShiftTable hL (.eqRefl (N * phi L))

/-- Every coefficient operator `op L A` lies in the regular algebra of the computed
cyclotomic multiplication table `multiplication one L zero (phi L)`. -/
theorem op_inRegAlg_cyclotomic {L : PTm n} (A : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] inRegAlg (multiplication one L zero (phi L)) (stdCol (phi L) zero) (phi L) (op L A) := by
  unfold inRegAlg
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hc] with [hL] using
    [subst_matEq, subst_matMul, subst_stdCol, subst_op, subst_multiplication, phi,
     InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  ipra_scope c sh Δ
  let F := multiplication one (sh L) zero (phi (sh L))
  let h := phi (sh L)
  let e := stdCol h zero
  let X := op (sh L) (sh A)
  have halg := cyclotomic_algebra (Γ := Δ) hL
  have hreg : Δ ⊢[PRAAx] matEq (regRep F h (stdCol h c)) (op (sh L) (basis h c)) h h :=
    matEq_trans (regRep_stdCol F h c hc) (base_operator hL hc)
  have hunit : Δ ⊢[PRAAx] matEq (algMul F h (stdCol h c) e) (stdCol h c) h one :=
    basis_right_unit (Γ := Δ) zero hL (one_mul h).eqSymm hc
  have hrev : Δ ⊢[PRAAx] matEq
      (matMul (regRep F h (matMul X e h h one)) (stdCol h c) h h one)
      (matMul X (stdCol h c) h h one) h one :=
    ipra_chain matEq_trans [
      algMul_comm halg (matMul X e h h one) (stdCol h c),
      matMul_congr_left (matMul X e h h one) h h one hreg,
      matEq_symm (matMul_assoc (op (sh L) (basis h c)) X e h h h one),
      matMul_congr_left e h h one (op_commute (basis h c) (sh A) hL),
      matMul_assoc X (op (sh L) (basis h c)) e h h h one,
      matMul_congr_right X h h one (matMul_congr_left e h h one (matEq_symm hreg)),
      matMul_congr_right X h h one hunit]
  exact matEq_symm hrev

end CyclotomicRadicalBlockShiftBridge

-- ============================================================================
-- Section 2: Kummer field law, orderData, CyclicInclusion, and Hilbert 90
-- ============================================================================

section CyclotomicRadicalKummerFieldAndOrderData

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Field law for `radicalOrder N L A` from a base-element Kummer twist over
`cyclotomicOrder L`, with no manual `commF`, `htab`, or `inRegAlg` hypotheses. -/
theorem radicalOrder_isRatField_of_base_kummer_twist
    {Γ₁ : List (Fm PTm 1)} {N L A Ω aΩ r J₀ L₀ ω Sig u₀ : PTm 1}
    (hN : Γ₁ ⊢[PRAAx] le one N) (hL : Γ₁ ⊢[PRAAx] le one L)
    (fldΩ : Γ₁ ⊢[PRAAx] isRatField Ω aΩ r)
    (hA_det : Γ₁ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (op L A) (phi L)))
    (hbase : Γ₁ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift (phi L)))
        (Syn.shift r) (Syn.shift (phi L))))
    (hroot : Γ₁ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r (phi L))
      (matMul J₀ (op L A) r (phi L) (phi L)) r (phi L))
    (hfree : Γ₁ ⊢[PRAAx] freePowers (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N)
    (left₀ : Γ₁ ⊢[PRAAx] matEq (matMul L₀ J₀ (phi L) r (phi L)) (identityMat (phi L)) (phi L) (phi L))
    (hSig₀ : Γ₁ ⊢[PRAAx] matEq (matMul Sig J₀ r r (phi L)) J₀ r (phi L))
    (hSigω : Γ₁ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r (phi L) one)) r r r) Sig r r r)
      r r) :
    Γ₁ ⊢[PRAAx] isRatField (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L) :=
  blockShift_isRatField_of_base_kummer_twist
    (cyclotomic_algebra hL) fldΩ hN (phi_positive hL) (.eqRefl (N * phi L))
    (radicalOrder_isBlockShiftTable N L A hL) (op_inRegAlg_cyclotomic A hL) hA_det
    hbase hroot hfree left₀ hSig₀ hSigω

/-- Full `orderData` for `radicalOrder N L A` from a base-element Kummer twist and
integrality of the radicand rows `A`, requiring zero `wf` or `integerRect (op L A)` proofs. -/
theorem radicalOrder_orderData_of_base_kummer_twist
    {Γ₁ : List (Fm PTm 1)} {N L A Ω aΩ r J₀ L₀ ω Sig u₀ : PTm 1}
    (hN : Γ₁ ⊢[PRAAx] le one N) (hL : Γ₁ ⊢[PRAAx] le one L)
    (hA_int : Γ₁ ⊢[PRAAx] integerRows A (phi L) zero)
    (fldΩ : Γ₁ ⊢[PRAAx] isRatField Ω aΩ r)
    (hA_det : Γ₁ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (op L A) (phi L)))
    (hbase : Γ₁ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift (phi L)))
        (Syn.shift r) (Syn.shift (phi L))))
    (hroot : Γ₁ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r (phi L))
      (matMul J₀ (op L A) r (phi L) (phi L)) r (phi L))
    (hfree : Γ₁ ⊢[PRAAx] freePowers (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N)
    (left₀ : Γ₁ ⊢[PRAAx] matEq (matMul L₀ J₀ (phi L) r (phi L)) (identityMat (phi L)) (phi L) (phi L))
    (hSig₀ : Γ₁ ⊢[PRAAx] matEq (matMul Sig J₀ r r (phi L)) J₀ r (phi L))
    (hSigω : Γ₁ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r (phi L) one)) r r r) Sig r r r)
      r r) :
    Γ₁ ⊢[PRAAx] orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D :=
  radicalOrder_data hN hL hA_int
    (radicalOrder_isRatField_of_base_kummer_twist hN hL fldΩ hA_det
      hbase hroot hfree left₀ hSig₀ hSigω)

/-- End-to-end `CyclicInclusion` for `radicalOrder N L A` over `cyclotomicOrder L`
from a base-element Kummer twist, with zero `wf`, `htab`, or `(N * phi L)`-retraction. -/
theorem radicalOrder_kummer_cyclicInclusion
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    CyclicInclusion M x p q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  intro p q U
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hN, hL, hA_int, fldΩ, hA_det, hbase, hroot, hcyc, left₀, hSig₀, hSigω] =>
      radicalOrder_orderData_of_base_kummer_twist hN hL hA_int fldΩ hA_det
        hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory M x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  exact blockShift_cyclicInclusion (p := p) (q := q) ord_p ord_q hN dim unit_p unit_q htab hB hcyc

/-- Automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 on `(radicalOrder N L A).enlarged`,
requiring zero manual Lagrange witnesses, separability filters, `htab`, or `wf`. -/
theorem radicalOrder_kummer_hilbert90
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ W r : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (iw : integerRect W (N * phi L) one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let U := regRep q.E (phi L) u₀
      matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L)))
        (projection N (phi L)) N) W (var 0))
        (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let p := radicalOrder N L A
    let V := transportMatrix p p (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
    let γ := twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  intro p V γ
  let q := cyclotomicOrder L
  let U := regRep q.E (phi L) u₀
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hN, hL, hA_int, fldΩ, hA_det, hbase, hroot, hcyc, left₀, hSig₀, hSigω] =>
      radicalOrder_orderData_of_base_kummer_twist hN hL hA_int fldΩ hA_det
        hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory M x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  exact blockShift_kummer_hilbert90 (p := p) (q := q) ord_p ord_q hN2 dim unit_p unit_q htab hB hA_det hcyc iw hr hn

end CyclotomicRadicalKummerFieldAndOrderData

-- ============================================================================
-- Section 3: Sample-free cyclic quotient index and residue-tag orbit locking
-- ============================================================================

section SampleFreeCyclotomicKummerIndexAndOrbitLocking

/-- Exact equality `(maximalCyclicQuotient (radicalOrder N L A) (cyclotomicOrder L) ...).card ≐ N`
from any `Separates` filter, with zero external Gaussian row-test hypotheses (using
`RadicalOrderProgram.CyclicInclusion.index_of_computed_radical`). -/
theorem radicalOrder_maximalCyclicQuotient_card_eq_of_separates
    {M : PRAModel} {x : M.V} {N L A U B_f C_f r_f : PTm 1}
    (ord_p : orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory M x)
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (hN : le one N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e U (phi L) N ∈ theory M x)
    (f : Separates M x (radicalOrder N L A).enlarged.E
      (transportMatrix (radicalOrder N L A) (radicalOrder N L A) (blockPowerAction U N (phi L)))
      (N * phi L) N B_f C_f r_f) :
    ((maximalCyclicQuotient (radicalOrder N L A) (cyclotomicOrder L)
      (blockPowerAction U N (phi L)) (projection N (phi L)) N).card ≐ N) ∈ theory M x := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  let S := blockPowerAction U N (phi L)
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory M x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  have c := blockShift_cyclicInclusion (p := p) (q := q) ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have hle := blockShift_maximalCyclicQuotient_card_le (p := p) (q := q) ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have orig : matEq (matMul S (inclusion N (phi L)) p.d p.d q.d)
      (inclusion N (phi L)) p.d q.d ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  have hge := c.index_of_computed_radical f orig hL3
  exact ipra_fact [hle, hge] => le_antisymm hle hge

/-- Sample-free exact cyclic quotient cardinality for `radicalOrder N L A` when
`kummerLagrangeInv` is integral. -/
theorem radicalOrder_kummer_unimodular_maximalCyclicQuotient_card_eq
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) (N * phi L) one ∈ theory M x) :
    ((maximalCyclicQuotient (radicalOrder N L A) (cyclotomicOrder L)
      (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
      (projection N (phi L)) N).card ≐ N) ∈ theory M x := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hN, hL, hA_int, fldΩ, hA_det, hbase, hroot, hcyc, left₀, hSig₀, hSigω] =>
      radicalOrder_orderData_of_base_kummer_twist hN hL hA_int fldΩ hA_det
        hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory M x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  have f := blockShift_kummer_separates_of_integral_inv (p := p) (q := q) ord_p ord_q hN2 dim unit_p unit_q
    htab hB hA_det hcyc iinv
  exact radicalOrder_maximalCyclicQuotient_card_eq_of_separates ord_p ord_q hN hL3 hcyc f

/-- Sample-free exact cyclic quotient cardinality for `radicalOrder N L A` from the
denominator-cleared Kummer witness paired with one coprime auxiliary Lagrange pair. -/
theorem radicalOrder_kummer_coprime_maximalCyclicQuotient_card_eq
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ α₂ δ₂ q₂ : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L)) p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x) :
    ((maximalCyclicQuotient (radicalOrder N L A) (cyclotomicOrder L)
      (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
      (projection N (phi L)) N).card ≐ N) ∈ theory M x := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hN, hL, hA_int, fldΩ, hA_det, hbase, hroot, hcyc, left₀, hSig₀, hSigω] =>
      radicalOrder_orderData_of_base_kummer_twist hN hL hA_int fldΩ hA_det
        hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory M x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  have f := blockShift_kummer_separates_of_coprime_aux (p := p) (q := q) ord_p ord_q hN2 dim unit_p unit_q
    htab hB hA_det hcyc hq₂ hcop iα₂ iδ₂ hval₂
  exact radicalOrder_maximalCyclicQuotient_card_eq_of_separates ord_p ord_q hN hL3 hcyc f

/-- End-to-end `EulerProjection` for `radicalOrder N L A` over `cyclotomicOrder L`,
requiring zero `wf`, `htab`, or `(N * phi L)`-retraction. -/
theorem radicalOrder_kummer_eulerProjection
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  have c := radicalOrder_kummer_cyclicInclusion ord_q fldΩ hN hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω
  have orig : matEq (matMul (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
      (inclusion N (phi L)) (N * phi L) (N * phi L) (phi L))
      (inclusion N (phi L)) (N * phi L) (phi L) ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  exact cyclic_residueOrbit_eulerProjection (p := radicalOrder N L A) (q := cyclotomicOrder L) c orig pres_q t hr htag_one

/-- Sample-free, `wf`-free, retraction-free, and `hlow`-free residue-tag orbit locking
for `radicalOrder N L A` over `cyclotomicOrder L` when `kummerLagrangeInv` is integral. -/
theorem radicalOrder_kummer_unimodular_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) (N * phi L) one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have c := radicalOrder_kummer_cyclicInclusion ord_q fldΩ hN hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω
  have orig : matEq (matMul (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
      (inclusion N (phi L)) (N * phi L) (N * phi L) (phi L))
      (inclusion N (phi L)) (N * phi L) (phi L) ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  have hmax := radicalOrder_kummer_unimodular_maximalCyclicQuotient_card_eq
    ord_q fldΩ hN2 hL3 hA_int hA_det hcyc hbase hroot left₀ hSig₀ hSigω iinv
  exact cyclic_orbit_locks_residueTag (p := radicalOrder N L A) (q := cyclotomicOrder L) c orig pres_q t hr htag_one hmax ha hb

/-- Sample-free, `wf`-free, retraction-free, and `hlow`-free residue-tag orbit locking
for `radicalOrder N L A` over `cyclotomicOrder L` from the denominator-cleared Kummer
witness paired with one coprime auxiliary Lagrange pair `(α₂, δ₂, q₂)`. -/
theorem radicalOrder_kummer_coprime_orbit_locks_residueTag
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a J₀ L₀ ω Sig u₀ α₂ δ₂ q₂ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ (phi L) r_a (phi L)) (identityMat (phi L)) (phi L) (phi L) ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L)) p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have c := radicalOrder_kummer_cyclicInclusion ord_q fldΩ hN hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω
  have orig : matEq (matMul (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
      (inclusion N (phi L)) (N * phi L) (N * phi L) (phi L))
      (inclusion N (phi L)) (N * phi L) (phi L) ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  have hmax := radicalOrder_kummer_coprime_maximalCyclicQuotient_card_eq
    ord_q fldΩ hN2 hL3 hA_int hA_det hcyc hbase hroot left₀ hSig₀ hSigω
    hq₂ hcop iα₂ iδ₂ hval₂
  exact cyclic_orbit_locks_residueTag (p := radicalOrder N L A) (q := cyclotomicOrder L) c orig pres_q t hr htag_one hmax ha hb

end SampleFreeCyclotomicKummerIndexAndOrbitLocking

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
