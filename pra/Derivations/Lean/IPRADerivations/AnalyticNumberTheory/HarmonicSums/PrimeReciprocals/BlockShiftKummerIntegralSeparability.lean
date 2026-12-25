import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnScale
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.BlockShiftKummerLagrangeWitness

/-! # Integral denominator-cleared Kummer separability, Hilbert 90, and orbit locking

Capstone of the 0-GRH block-shift radical stack (Waves 89–95):

1. **Section 1 (`ScaledSeparatesAndHilbert90`)**:
   - `scaled_filtered_orbit` and `scaled_filtered_orbit_nonzero`: any filter satisfying
     `filtered E d A B (identityMat d) m ≈ scaleMat (natCode c) (identityMat d) d d`
     with `c ≥ 1` and `annihilates E d A B P m n` proves `scaledOrbit P d r n ≠ 0`.
   - `ScaledSeparates`, `Separates.toScaledSeparates`, and
     `hilbert90_of_scaledSeparates`: exact integral Hilbert 90 on `p.enlarged` directly
     from a scaled separating filter via `CyclicInclusion.solution_of_nonzero`.
   - `cyclic_scaledSeparates_of_one_lagrange` and
     `enlarged_cyclic_scaledSeparates_of_one_lagrange`: 1-pair scaled Lagrange filters
     transported through `embedOver`.
2. **Section 2 (`DenominatorClearedKummerWitness`)**:
   - `kummerTheta`, `kummerTheta_integer`, `kummerLagrangeScale`,
     `kummerLagrangeCleared`, `kummerLagrangeScale_pos`, `kummerLagrangeCleared_integer`,
     and `kummerLagrangeScale_prime_unit`.
   - `blockShift_lagrangeProd_kummerTheta_cleared` and
     `blockShiftTable_lagrangeProd_kummerTheta_cleared`: exact cleared 1-pair Kummer
     Lagrange product identity with zero manual Lagrange witnesses.
   - `blockShift_kummer_scaledSeparates`, `blockShift_kummer_hilbert90`, and
     `canonicalBlockShift_kummer_hilbert90`: automatic integral degree-`N` Hilbert 90
     for block-shift radical orders (`N ≥ 2`).
3. **Section 3 (`OnePairAndCoprimeKummerOrbitLocking`)**:
   - `blockShift_maximalCyclicQuotient_card_eq_of_one_lagrange`.
   - `blockShift_kummer_separates_of_integral_inv` and
     `blockShift_kummer_separates_of_coprime_aux`: exact `Separates` on `p.enlarged`
     from either an integral Kummer inverse or one coprime auxiliary Lagrange pair.
   - `canonicalBlockShift_kummer_unimodular_orbit_locks_residueTag` and
     `canonicalBlockShift_kummer_coprime_orbit_locks_residueTag`: table-free, `wf`-free,
     retraction-free, and `hlow`-free residue-tag orbit locking.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matAdd_zero_right matNeg zeroMat subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (integralCycle power subst_power power_zero freePowers)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct
  (annihilates subst_annihilates annihilates_at annihilates_twist filtered subst_filtered
   filtered_add filtered_congr filtered_scale filtered_zero_input respects subst_respects
   scalar_identity_nonzero scaledOrbit subst_scaledOrbit scaledOrbit_zero scaledOrbit_succ
   twistedWitness)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (block subst_block inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis integerRect subst_integerRect integer_identity integer_kron integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_of_eq matEq_refl matEq_symm
   matEq_trans matMul subst_matMul matMul_congr_left matMul_congr_right wellFormedRect)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors (matSub)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg isCommRatAlg isRatAlg_leftUnit regRep regRep_congr_matEq regRep_scale
   stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Scaled separating filters and integral Hilbert 90
-- ============================================================================

section ScaledSeparatesAndHilbert90

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_orbit_read_prefix (E d A B P m c r j : PTm k)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m)
      (scaleMat (natCode c) (identityMat d) d d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m (succ j)) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r (succ j)) m)
      (scaleMat (natCode (c * pw r j)) (identityMat d) d d) d d := by
  ipra_binduct_upto j using [subst_matEq, subst_filtered, subst_scaledOrbit, subst_scaleMat,
    subst_natCode, pw, subst_identityMat, PTm.subst_mul]
  · have first : Γ ⊢[PRAAx] matEq (scaledOrbit P d r (succ zero)) (identityMat d) d d := by
      ipra_rw [scaledOrbit_succ, scaledOrbit_zero, power_zero] using
        [subst_matEq, subst_matAdd, subst_scaleMat]
      ipra_mat_expr
    have hmul : Γ ⊢[PRAAx] c * pw r zero ≐ c :=
      (congrMul (.eqRefl c) (pw_zero r)).eqTrans (by ipra_ring : Γ ⊢[PRAAx] c * one ≐ c)
    exact ipra_chain matEq_trans [
      filtered_congr E A B m first,
      unit,
      matEq_symm (RationalMatrixValuation.nat_scale_congr (identityMat d) d d hmul)]
  · ipra_step [ih, hi] with [kill] using [subst_matEq, subst_filtered, subst_scaledOrbit,
      subst_scaleMat, subst_natCode, pw, subst_identityMat, subst_annihilates, PTm.subst_mul]
    ipra_scope i sh Δ
    ipra_rw [scaledOrbit_succ] using [subst_matEq, subst_filtered]
    have off := annihilates_at kill (Common.succ_le_succ hi) (Common.one_le_succ _)
    have hnum : Δ ⊢[PRAAx] sh r * (sh c * pw (sh r) i) ≐ sh c * pw (sh r) (succ i) :=
      (by ipra_ring : Δ ⊢[PRAAx] sh r * (sh c * pw (sh r) i) ≐ sh c * (pw (sh r) i * sh r)).eqTrans
        (congrMul (.eqRefl (sh c)) (pw_succ (sh r) i).eqSymm)
    exact ipra_chain matEq_trans [
      filtered_add _ _ _ _ _ _ _,
      matAdd_congr_matEq (filtered_scale _ _ _ _ _ _ _) off,
      matAdd_zero_right _ _ _,
      scaleMat_congr_matEq (rationalEq_refl (natCode (sh r))) ih,
      RationalMatrixValuation.nat_scale_mul (sh r) (sh c * pw (sh r) i) _ _ _,
      RationalMatrixValuation.nat_scale_congr _ _ _ hnum]

/-- A scaled separating filter reads `scaledOrbit P d r n` as `(c * r^(n-1)) · I_d`. -/
theorem scaled_filtered_orbit (E d A B P m c r n : PTm k)
    (hn : Γ ⊢[PRAAx] le one n)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m)
      (scaleMat (natCode c) (identityMat d) d d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r n) m)
      (scaleMat (natCode (c * pw r (pred n))) (identityMat d) d d) d d := by
  have step := Common.pos_of_one_le hn
  ipra_rw [step] at kill using [subst_annihilates]
  have h := scaled_orbit_read_prefix E d A B P m c r (pred n) unit kill
  ipra_rw [← step] at h using [subst_matEq, subst_filtered, subst_scaledOrbit]
  exact h

/-- A positive scalar-preserving filter annihilating positive powers forces
`scaledOrbit P d r n` to be nonzero. -/
theorem scaled_filtered_orbit_nonzero {E d A B P m c r n : PTm k}
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le one r) (hn : Γ ⊢[PRAAx] le one n)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m)
      (scaleMat (natCode c) (identityMat d) d d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m n) :
    Γ ⊢[PRAAx] neg (matEq (scaledOrbit P d r n) (zeroMat d d) d d) := by
  have read := scaled_filtered_orbit E d A B P m c r n hn unit kill
  have hpos := Common.one_le_mul c (pw r (pred n)) hc (pw_one_le hr (pred n))
  have nz := scalar_identity_nonzero hd hpos
  refine .impI (nz.wk.impE ?_)
  exact ipra_chain matEq_trans [
    matEq_symm read.wk,
    filtered_congr E A B m Prf.hyp0,
    filtered_zero_input E d A B m]

/-- Integral coefficients for a filter mapping `I_d` to `c · I_d` (`c ≥ 1`) and
annihilating every nontrivial power in a period `n`. -/
structure ScaledSeparates (M : PRAModel) (x : M.V) (E S d n A B m c : PTm 1) : Prop where
  pos : le one c ∈ theory M x
  left : integerRect A d m ∈ theory M x
  right : integerRect B d m ∈ theory M x
  unit : matEq (filtered E d A B (identityMat d) m) (scaleMat (natCode c) (identityMat d) d d) d d ∈ theory M x
  kill : annihilates E d A B S m n ∈ theory M x

/-- Every exact `Separates` filter is a `ScaledSeparates` filter with scale `c = 1`. -/
theorem Separates.toScaledSeparates {M : PRAModel} {x : M.V} {E S d n A B m : PTm 1}
    (f : Separates M x E S d n A B m) :
    ScaledSeparates M x E S d n A B m one :=
  ⟨of_derivation (M := M) (x := x) .nil (le_refl one), f.left, f.right,
   ipra_fact [u := f.unit] => matEq_trans u (matEq_symm (scaleMat_one (identityMat d) d d)),
   f.kill⟩

/-- Integral Hilbert 90 from any `ScaledSeparates` filter (no unimodularity required). -/
theorem hilbert90_of_scaledSeparates {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {S P I n U r A B m c₀ : PTm 1}
    (c : CyclicInclusion M x p q S P I n)
    (f : ScaledSeparates M x p.enlarged.E (transportMatrix p p S) p.d n A B m c₀)
    (iu : integerRect U p.d one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P n) U (var 0))
      (scaleMat (natCode (pw r n)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix p p S
    let γ := twistedWitness p.enlarged.E V p.d U r n
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d U (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  refine c.solution_of_nonzero iu hn ?_
  have t := c.cyclic.descent
  ipra_derive [ord := t.source, act := t.action, hc₀ := f.pos, hr, pos := t.positive,
    unit := f.unit, kill := f.kill]
  exact scaled_filtered_orbit_nonzero ord.andE₂.andE₂.andE₂.andE₂ hc₀ hr pos unit
    (annihilates_twist U ord.andE₁.andE₁ act kill)

/-- Construct a degree-`N` `ScaledSeparates` witness from one integral Lagrange pair
`(α, δ)` satisfying `δ · lagrangeProd ... α (pred N) ≈ c₀ · e` with `c₀ ≥ 1`. -/
theorem cyclic_scaledSeparates_of_one_lagrange {M : PRAModel} {x : M.V}
    {E e d D S N α δ c₀ : PTm 1}
    (hc₀ : le one c₀ ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (ord : orderData E e d D ∈ theory M x)
    (iS : integerRect S d d ∈ theory M x)
    (act : respects E S d ∈ theory M x)
    (iα : integerRect α d one ∈ theory M x)
    (iδ : integerRect δ d one ∈ theory M x)
    (hval : matEq (algMul E d δ (lagrangeProd E e S d α (pred N)))
      (scaleMat (natCode c₀) e d one) d one ∈ theory M x) :
    ScaledSeparates M x E S d N
      (lagrangeLeft E e S d α δ (pred N))
      (lagrangeRight E e S d α δ (pred N))
      (pw two (pred N)) c₀ := by
  refine ⟨hc₀, ?_, ?_, ?_, ?_⟩
  · exact ipra_fact [ord, iS, iα, iδ] =>
      lagrangeLeft_integer (pred N) ord.andE₂.andE₁ iS iα iδ
  · exact ipra_fact [ord, iα] =>
      lagrangeRight_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iα
  · exact ipra_fact [ord, hval] =>
      ipra_chain matEq_trans [
        lagrangeFilter_identity (pred N) ord.andE₁.andE₁,
        regRep_congr_matEq hval,
        regRep_scale (natCode c₀) E d e,
        scaleMat_congr_matEq (rationalEq_refl _) (isRatAlg_leftUnit ord.andE₁.andE₁.andE₁)]
  · exact ipra_fact [hN, ord, act] =>
      lagrangeFilter_annihilates hN ord.andE₁.andE₁ act

/-- Transport a scaled 1-pair integral degree-`N` Lagrange witness on `p` to
`ScaledSeparates` on `p.enlarged`. -/
theorem enlarged_cyclic_scaledSeparates_of_one_lagrange {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S N α δ c₀ : PTm 1}
    (hc₀ : le one c₀ ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα : integerRect α p.d one ∈ theory M x)
    (iδ : integerRect δ p.d one ∈ theory M x)
    (hval : matEq (algMul p.E p.d δ (lagrangeProd p.E p.e S p.d α (pred N)))
      (scaleMat (natCode c₀) p.e p.d one) p.d one ∈ theory M x) :
    let V := transportMatrix p p S
    ScaledSeparates M x p.enlarged.E V p.d N
      (lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α) (embedOver p δ) (pred N))
      (lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α) (embedOver p δ) (pred N))
      (pw two (pred N)) c₀ := by
  intro V
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ord := t.source] => OrderProgram.enlarged_data (p := p) ord
  have iV : integerRect V p.d p.d ∈ theory M x :=
    (t.matrix (action_of_respects (p := p) t.source act)).1
  have actE : respects p.enlarged.E V p.d ∈ theory M x :=
    t.respects_matrix act
  have eiα : integerRect (embedOver p α) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα] => (embedOver_spec ord iα).andE₁
  have eiδ : integerRect (embedOver p δ) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iδ] => (embedOver_spec ord iδ).andE₁
  have hL := embedOver_lagrangeProd (pred N) t act iα
  have hvalE : matEq (algMul p.enlarged.E p.d (embedOver p δ)
      (lagrangeProd p.enlarged.E p.enlarged.e V p.d (embedOver p α) (pred N)))
      (scaleMat (natCode c₀) p.enlarged.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord := t.source, iS := t.integral, iα, iδ, hL, hval]
    have iLP := lagrangeProd_integer (pred N) ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iS iα
    have ip := integer_product ord.andE₂.andE₁ iδ iLP
    have sp := embedOver_spec ord ip
    have bf := OrderProgram.basis_data (p := p) ord
    have hemb_val : _ ⊢[PRAAx]
        matEq (embedOver p (algMul p.E p.d δ (lagrangeProd p.E p.e S p.d α (pred N))))
          (scaleMat (natCode c₀) p.enlarged.e p.d one) p.d one :=
      RationalKernelProduct.cancel_left bf.andE₂.andE₁ (ipra_chain matEq_trans [
        sp.andE₂,
        scaleMat_congr_matEq (rationalEq_refl _) hval,
        RationalMatrixScaling.scaleMat_scaleMat (natCode p.denom) (natCode c₀) p.e p.d one,
        scaleMat_congr_matEq
          (RationalDivision.rationalEq_of_eq (RationalAlgebra.multiply_commutative _ _))
          (matEq_refl p.e p.d one),
        matEq_symm (RationalMatrixScaling.scaleMat_scaleMat (natCode c₀) (natCode p.denom) p.e p.d one),
        scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm bf.andE₂.andE₂),
        matEq_symm (RationalMatrixScaling.scaleMat_mul_left (natCode c₀) p.basis p.enlarged.e p.d p.d one)])
    exact ipra_chain matEq_trans [
      matMul_congr_right _ p.d p.d one hL,
      matEq_symm (embedOver_mul ord iδ iLP),
      hemb_val]
  exact cyclic_scaledSeparates_of_one_lagrange hc₀ hN ordE iV actE eiα eiδ hvalE

end ScaledSeparatesAndHilbert90

-- ============================================================================
-- Section 2: Denominator-cleared Kummer witness and automatic Hilbert 90
-- ============================================================================

section DenominatorClearedKummerWitness

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The canonical Kummer radical generator `θ = block N h one · stdCol h zero`. -/
def kummerTheta (N h d : PTm n) : PTm n :=
  matMul (block N h one) (stdCol h zero) d h one

ipra_subst kummerTheta [subst_matMul, subst_block, subst_stdCol,
  InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]

/-- `kummerTheta N h d` is integral whenever `N ≥ 2`, `h ≥ 1`, and `d = N * h`. -/
theorem kummerTheta_integer {N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] integerRect (kummerTheta N h d) d one := by
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  have hcol : Γ ⊢[PRAAx] integerRect (stdCol N one) N one :=
    RationalLatticeBox.integer_column (j := one) (integer_identity N) h1N
  have hbk : Γ ⊢[PRAAx] integerRect (RationalFirstBlock.block N h one) (N * h) (one * h) :=
    integer_kron hcol (integer_identity h)
  have hb : Γ ⊢[PRAAx] integerRect (block N h one) d h := by
    ipra_rw [dim.eqSymm, one_mul h] at hbk using [subst_integerRect]
    exact hbk
  have he0 : Γ ⊢[PRAAx] integerRect (stdCol h zero) h one :=
    RationalLatticeBox.integer_column (j := zero) (integer_identity h) hh
  exact integer_mul hb he0

/-- Positive common denominator clearing `kummerLagrangeInv B U N h d`. -/
def kummerLagrangeScale (B U N h d : PTm n) : PTm n :=
  RationalMatrixDenominator.clear (kummerLagrangeInv B U N h d) d one

ipra_subst kummerLagrangeScale [RationalMatrixDenominator.subst_clear, subst_kummerLagrangeInv]

/-- Integral scaled Kummer Lagrange inverse `c · kummerLagrangeInv B U N h d`. -/
def kummerLagrangeCleared (B U N h d : PTm n) : PTm n :=
  scaleMat (natCode (kummerLagrangeScale B U N h d)) (kummerLagrangeInv B U N h d) d one

ipra_subst kummerLagrangeCleared [subst_scaleMat, subst_natCode,
  subst_kummerLagrangeScale, subst_kummerLagrangeInv]

/-- `kummerLagrangeScale B U N h d` is at least `1`. -/
theorem kummerLagrangeScale_pos (B U N h d : PTm n) :
    Γ ⊢[PRAAx] le one (kummerLagrangeScale B U N h d) :=
  RationalMatrixDenominator.positive (kummerLagrangeInv B U N h d) d one

/-- `kummerLagrangeCleared B U N h d` is always an integral `d × 1` column vector. -/
theorem kummerLagrangeCleared_integer (B U N h d : PTm n) :
    Γ ⊢[PRAAx] integerRect (kummerLagrangeCleared B U N h d) d one :=
  RationalMatrixDenominator.integer (kummerLagrangeInv B U N h d) d one

/-- Any prime at which `kummerLagrangeInv B U N h d` is locally integral does not divide
`kummerLagrangeScale B U N h d`. -/
theorem kummerLagrangeScale_prime_unit {p B U N h d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hint : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect p (kummerLagrangeInv B U N h d) d one) :
    Γ ⊢[PRAAx] neg (dvd p (kummerLagrangeScale B U N h d)) :=
  RationalColumnDenominator.scale_unit p (kummerLagrangeInv B U N h d) d one hp hint

/-- Cleared integral Kummer Lagrange identity inside any degree-`N` (`N ≥ 2`) block-shift
radical algebra. -/
theorem blockShift_lagrangeProd_kummerTheta_cleared {E F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    let c := kummerLagrangeScale B U N h d
    let δ := kummerLagrangeCleared B U N h d
    let θ := kummerTheta N h d
    let S := blockPowerAction U N h
    Γ ⊢[PRAAx] matEq
      (algMul E d δ (lagrangeProd E (stdCol d zero) S d θ (pred N)))
      (scaleMat (natCode c) (stdCol d zero) d one) d one := by
  intro c δ θ S
  have hinv := blockShift_lagrangeProd_theta_mul_inv hN2 hh dim halg_p halg_q htab hB hB_det hU hfree
  exact ipra_chain matEq_trans [
    matMul_congr_left _ d d one (regRep_scale (natCode c) E d (kummerLagrangeInv B U N h d)),
    scaleMat_mul_right (natCode c) (regRep E d (kummerLagrangeInv B U N h d)) _ d d one,
    scaleMat_congr_matEq (rationalEq_refl _) hinv]

/-- Table-free specialization of `blockShift_lagrangeProd_kummerTheta_cleared` for
`blockShiftTable F B N h`. -/
theorem blockShiftTable_lagrangeProd_kummerTheta_cleared {F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    let E := blockShiftTable F B N h
    let c := kummerLagrangeScale B U N h d
    let δ := kummerLagrangeCleared B U N h d
    let θ := kummerTheta N h d
    let S := blockPowerAction U N h
    Γ ⊢[PRAAx] matEq
      (algMul E d δ (lagrangeProd E (stdCol d zero) S d θ (pred N)))
      (scaleMat (natCode c) (stdCol d zero) d one) d one := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  have htab := blockShiftTable_isBlockShiftTable (F := F) (B := B) (N := N) (h := h) dim
  have halg_p := blockShiftTable_isCommRatAlg halg_q hN hh dim hB
  exact blockShift_lagrangeProd_kummerTheta_cleared hN2 hh dim halg_p halg_q htab hB hB_det hU hfree

private theorem commAlg_stdCol_of_unit_is {E e d : PTm n}
    (h0 : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (huq : Γ ⊢[PRAAx] matEq e (stdCol d zero) d one) :
    Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d := by
  refine RationalCommutingBasis.algebra (.allI (.impI ?_)) h0.andE₂
  have h0' := h0.shift; unfold Fm.shift at h0'
  rw [RationalStarAlgebraTraceForm.subst_isCommRatAlg] at h0'
  have huq' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (Syn.shift e) (Syn.shift (stdCol d zero)) (Syn.shift d) one := by
    have h := huq.shift; unfold Fm.shift at h
    rw [subst_matEq, InductTactics.subst_one] at h; exact h
  have hi : (lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift d) := Prf.hyp0
  have hat := RationalStarAlgebraTraceForm.isRatAlg_rightUnit_at h0'.andE₁.wk hi
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm huq'.wk)) hat

private theorem lagrangeProd_congr_e {E e₁ e₂ S d α : PTm n} (k : PTm n)
    (he : Γ ⊢[PRAAx] matEq e₁ e₂ d one) :
    Γ ⊢[PRAAx] matEq (lagrangeProd E e₁ S d α k) (lagrangeProd E e₂ S d α k) d one := by
  ipra_binduct k using [subst_matEq, subst_lagrangeProd]
  · exact ipra_chain matEq_trans [
      matEq_of_eq (lagrangeProd_zero E e₁ S d α),
      he,
      matEq_symm (matEq_of_eq (lagrangeProd_zero E e₂ S d α))]
  · ipra_step [ih] using [subst_matEq, subst_lagrangeProd]
    ipra_scope j sh Δ
    exact ipra_chain matEq_trans [
      matEq_of_eq (lagrangeProd_succ (sh E) (sh e₁) (sh S) (sh d) (sh α) j),
      matMul_congr_left _ (sh d) (sh d) one (regRep_congr_matEq ih),
      matEq_symm (matEq_of_eq (lagrangeProd_succ (sh E) (sh e₂) (sh S) (sh d) (sh α) j))]

/-- Automatic `ScaledSeparates` on `p.enlarged` for any degree-`N` (`N ≥ 2`) block-shift
extension, built purely from `(kummerTheta, kummerLagrangeCleared, kummerLagrangeScale)`. -/
theorem blockShift_kummer_scaledSeparates {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x) :
    let S := blockPowerAction U N q.d
    let V := transportMatrix p p S
    let θ := kummerTheta N q.d p.d
    let δ := kummerLagrangeCleared B U N q.d p.d
    let c₀ := kummerLagrangeScale B U N q.d p.d
    ScaledSeparates M x p.enlarged.E V p.d N
      (lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p θ) (embedOver p δ) (pred N))
      (lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p θ) (embedOver p δ) (pred N))
      (pw two (pred N)) c₀ := by
  intro S V θ δ c₀
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have axis := blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have hc₀ : le one c₀ ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (kummerLagrangeScale_pos B U N q.d p.d)
  have iθ : integerRect θ p.d one ∈ theory M x :=
    ipra_fact [hN2, ord_q, dim] =>
      kummerTheta_integer hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim
  have iδ : integerRect δ p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (kummerLagrangeCleared_integer B U N q.d p.d)
  have hval : matEq (algMul p.E p.d δ (lagrangeProd p.E p.e S p.d θ (pred N)))
      (scaleMat (natCode c₀) p.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN2, dim, unit_p, unit_q, htab, hB, hB_det, hcyc]
    have halg_p := commAlg_stdCol_of_unit_is ord_p.andE₁.andE₁ unit_p
    have halg_q := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    have hU' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d U :=
      matEq_trans hcyc.andE₁ (regRep_congr_matEq (matMul_congr_right U q.d q.d one unit_q))
    have hc := blockShift_lagrangeProd_kummerTheta_cleared hN2 ord_q.andE₂.andE₂.andE₂.andE₂
      dim halg_p halg_q htab hB' hB_det hU' hcyc.andE₂.andE₂.andE₂
    have heq_lp := lagrangeProd_congr_e (E := p.E) (S := S) (α := θ) (pred N) unit_p
    exact ipra_chain matEq_trans [
      matMul_congr_right _ p.d p.d one heq_lp,
      hc,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm unit_p)]
  exact enlarged_cyclic_scaledSeparates_of_one_lagrange hc₀ hN axis.generator axis.action iθ iδ hval

/-- Automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 on `p.enlarged` for any block-shift
radical extension, requiring zero manual Lagrange or separability witnesses. -/
theorem blockShift_kummer_hilbert90 {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {B U N W r : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (iw : integerRect W p.d one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d))
      (projection N q.d) N) W (var 0))
      (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix p p (blockPowerAction U N q.d)
    let γ := twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have c := blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have f := blockShift_kummer_scaledSeparates ord_p ord_q hN2 dim unit_p unit_q htab hB hB_det hcyc
  exact hilbert90_of_scaledSeparates c f iw hr hn

/-- Automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 on an abstract block-shift table `E`
from a base-element Kummer twist, requiring zero manual Lagrange or separability witnesses. -/
theorem blockShift_kummer_twist_hilbert90 {M : PRAModel} {x : M.V}
    {q : OrderProgram} {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ W r : PTm 1}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iw : integerRect W (N * q.d) one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : let p := blockShiftOrderProgram E (N * q.d)
      let U := regRep q.E q.d u₀
      matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d))
        (projection N q.d) N) W (var 0))
        (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let p := blockShiftOrderProgram E (N * q.d)
    let V := transportMatrix p p (blockPowerAction (regRep q.E q.d u₀) N q.d)
    let γ := twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  intro p V γ
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [ord_q, fldΩ, hN, unit_q, htab, hB, hB_det, iB, hcyc, wf, hbase, hroot, left₀, hSig₀, hSigω]
    have commF := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    exact blockShift_orderData_of_base_kummer_twist commF fldΩ hN
      ord_q.andE₂.andE₂.andE₂.andE₂ (.eqRefl (N * q.d)) htab hB' hB_det ord_q.andE₂.andE₁ iB wf
      hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  exact blockShift_kummer_hilbert90 ord_p ord_q hN2 dim unit_p unit_q htab hB hB_det hcyc iw hr hn

/-- Table-free, `wf`-free, retraction-free, and separability-free automatic integral
degree-`N` (`N ≥ 2`) Hilbert 90 for `canonicalBlockShiftOrder q.E B N q.d`. -/
theorem canonicalBlockShift_kummer_hilbert90 {M : PRAModel} {x : M.V}
    {q : OrderProgram} {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ W r : PTm 1}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iw : integerRect W (N * q.d) one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : let p := canonicalBlockShiftOrder q.E B N q.d
      let U := regRep q.E q.d u₀
      matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d))
        (projection N q.d) N) W (var 0))
        (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let V := transportMatrix p p (blockPowerAction (regRep q.E q.d u₀) N q.d)
    let γ := twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_twist_hilbert90 ord_q fldΩ hN2 unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω iw hr hn

end DenominatorClearedKummerWitness

-- ============================================================================
-- Section 3: One-pair and coprime-auxiliary Kummer orbit locking
-- ============================================================================

section OnePairAndCoprimeKummerOrbitLocking

/-- Exact equality `(maximalCyclicQuotient p q S P N).card ≐ N` from a single integral
Lagrange witness `(α, γ)` on `p`. -/
theorem blockShift_maximalCyclicQuotient_card_eq_of_one_lagrange
    {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {B U N α γ m β J B_r H T : PTm 1} {V₁ V₂ : PTm 2}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (iα : integerRect α p.d one ∈ theory M x)
    (iγ : integerRect γ p.d one ∈ theory M x)
    (hunit : matEq (algMul p.E p.d γ (lagrangeProd p.E p.e (blockPowerAction U N q.d) p.d α (pred N)))
      p.e p.d one ∈ theory M x)
    (dim2 : (p.d ≐ two * (N * m)) ∈ theory M x)
    (count : le two (N * m) ∈ theory M x)
    (b : le one B_r ∈ theory M x)
    (j : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x) :
    let S := blockPowerAction U N q.d
    let I := inclusion N q.d
    let S' := transportMatrix p p S
    let D := p.d * orbitHeightBound S' p.d N
    let J' := two * J * D
    let B' := two * B_r * D * D
    let W := relativeTrace p q S (projection N q.d) N
    let τ := matMul β W one q.d p.d
    let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
    let Z := p.d * (F * p.enlarged.D) + (N * m) * B'
    let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
    let s := PeakPlan.choose p.enlarged (N * m) J' B' t
    let Q := s.Q (N * m) B'
    let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m
    (∀ k, lt k m ∈ theory M x → GaussianRowTest M x p.enlarged
      (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r)) →
    RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
      (matMul (RationalSignedTranspose.evenPrefix G p.d m)
        (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
      one q.d) one q.d H ∈ theory M x →
    ((maximalCyclicQuotient p q S (projection N q.d) N).card ≐ N) ∈ theory M x := by
  intro S I S' D J' B' W τ F Z t s Q G base trace
  have axis := blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have f := enlarged_cyclic_separates_of_one_lagrange hN axis.generator axis.action iα iγ hunit
  exact blockShift_maximalCyclicQuotient_card_eq_of_base_rows ord_p ord_q hN dim unit_p unit_q
    htab hB hcyc f dim2 count b j live base trace

/-- Exact `Separates` on `p.enlarged` from the single Kummer pair
`(kummerTheta, kummerLagrangeInv)` whenever `kummerLagrangeInv` is integral. -/
theorem blockShift_kummer_separates_of_integral_inv {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {B U N : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv B U N q.d p.d) p.d one ∈ theory M x) :
    let S := blockPowerAction U N q.d
    let V := transportMatrix p p S
    let θ := kummerTheta N q.d p.d
    let γ := kummerLagrangeInv B U N q.d p.d
    Separates M x p.enlarged.E V p.d N
      (lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p θ) (embedOver p γ) (pred N))
      (lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p θ) (embedOver p γ) (pred N))
      (pw two (pred N)) := by
  intro S V θ γ
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have axis := blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have iθ : integerRect θ p.d one ∈ theory M x :=
    ipra_fact [hN2, ord_q, dim] =>
      kummerTheta_integer hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim
  have hunit : matEq (algMul p.E p.d γ (lagrangeProd p.E p.e S p.d θ (pred N)))
      p.e p.d one ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN2, dim, unit_p, unit_q, htab, hB, hB_det, hcyc]
    have halg_p := commAlg_stdCol_of_unit_is ord_p.andE₁.andE₁ unit_p
    have halg_q := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    have hU' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d U :=
      matEq_trans hcyc.andE₁ (regRep_congr_matEq (matMul_congr_right U q.d q.d one unit_q))
    have hinv := blockShift_lagrangeProd_theta_mul_inv hN2 ord_q.andE₂.andE₂.andE₂.andE₂
      dim halg_p halg_q htab hB' hB_det hU' hcyc.andE₂.andE₂.andE₂
    have heq_lp := lagrangeProd_congr_e (E := p.E) (S := S) (α := θ) (pred N) unit_p
    exact ipra_chain matEq_trans [
      matMul_congr_right _ p.d p.d one heq_lp,
      hinv,
      matEq_symm unit_p]
  exact enlarged_cyclic_separates_of_one_lagrange hN axis.generator axis.action iθ iinv hunit

/-- Exact `Separates` on `p.enlarged` by pairing the denominator-cleared Kummer witness
`(kummerTheta, kummerLagrangeCleared, kummerLagrangeScale)` with a single auxiliary
Lagrange pair `(α₂, δ₂, q₂)` satisfying `gcd (kummerLagrangeScale ...) q₂ ≐ one`. -/
theorem blockShift_kummer_separates_of_coprime_aux {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {B U N α₂ δ₂ q₂ : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale B U N q.d p.d) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iδ₂ : integerRect δ₂ p.d one ∈ theory M x)
    (hval₂ : matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e (blockPowerAction U N q.d) p.d α₂ (pred N)))
      (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x) :
    let q₁ := kummerLagrangeScale B U N q.d p.d
    let δ₁ := kummerLagrangeCleared B U N q.d p.d
    let α₁ := kummerTheta N q.d p.d
    let u := bezoutPosLeft q₁ q₂
    let v := bezoutPosRight q₁ q₂
    let γ₁ := scaleMat (natCode u) δ₁ p.d one
    let γ₂ := matNeg (scaleMat (natCode v) δ₂ p.d one) p.d one
    let V := transportMatrix p p (blockPowerAction U N q.d)
    let m := pw two (pred N)
    let A₁ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let A₂ := lagrangeLeft p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    let B₁ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₁) (embedOver p γ₁) (pred N)
    let B₂ := lagrangeRight p.enlarged.E p.enlarged.e V p.d (embedOver p α₂) (embedOver p γ₂) (pred N)
    Separates M x p.enlarged.E V p.d N
      (RationalBlockMatrices.hcatMat A₁ A₂ p.d m m)
      (RationalBlockMatrices.hcatMat B₁ B₂ p.d m m) (m + m) := by
  intro q₁ δ₁ α₁ u v γ₁ γ₂ V m A₁ A₂ B₁ B₂
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have axis := blockShift_cyclicFixedAxis ord_p ord_q hN dim unit_p unit_q htab hB hcyc
  have hq₁ : le one q₁ ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (kummerLagrangeScale_pos B U N q.d p.d)
  have iα₁ : integerRect α₁ p.d one ∈ theory M x :=
    ipra_fact [hN2, ord_q, dim] =>
      kummerTheta_integer hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim
  have iδ₁ : integerRect δ₁ p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (kummerLagrangeCleared_integer B U N q.d p.d)
  have hval₁ : matEq (algMul p.E p.d δ₁
      (lagrangeProd p.E p.e (blockPowerAction U N q.d) p.d α₁ (pred N)))
      (scaleMat (natCode q₁) p.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN2, dim, unit_p, unit_q, htab, hB, hB_det, hcyc]
    have halg_p := commAlg_stdCol_of_unit_is ord_p.andE₁.andE₁ unit_p
    have halg_q := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    have hU' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d U :=
      matEq_trans hcyc.andE₁ (regRep_congr_matEq (matMul_congr_right U q.d q.d one unit_q))
    have hc := blockShift_lagrangeProd_kummerTheta_cleared hN2 ord_q.andE₂.andE₂.andE₂.andE₂
      dim halg_p halg_q htab hB' hB_det hU' hcyc.andE₂.andE₂.andE₂
    have heq_lp := lagrangeProd_congr_e (E := p.E) (S := blockPowerAction U N q.d) (α := α₁) (pred N) unit_p
    exact ipra_chain matEq_trans [
      matMul_congr_right _ p.d p.d one heq_lp,
      hc,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm unit_p)]
  exact enlarged_cyclic_separates_of_coprime_lagrange_bezout hN axis.generator axis.action
    hq₁ hq₂ hcop iα₁ iα₂ iδ₁ iδ₂ hval₁ hval₂

/-- Kummer-twisted orbit locking on an abstract block-shift table `E` when
`kummerLagrangeInv` is integral (discharging `hlow` automatically). -/
theorem blockShift_kummer_unimodular_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv B (regRep q.E q.d u₀) N q.d (N * q.d)) (N * q.d) one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p U k_p ν W F G
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [ord_q, fldΩ, hN, unit_q, htab, hB, hB_det, iB, hcyc, wf, hbase, hroot, left₀, hSig₀, hSigω]
    have commF := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    exact blockShift_orderData_of_base_kummer_twist commF fldΩ hN
      ord_q.andE₂.andE₂.andE₂.andE₂ (.eqRefl (N * q.d)) htab hB' hB_det ord_q.andE₂.andE₁ iB wf
      hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have f := blockShift_kummer_separates_of_integral_inv ord_p ord_q hN2 dim unit_p unit_q
    htab hB hB_det hcyc iinv
  have hcard : ((maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ≐ N) ∈ theory M x :=
    blockShift_maximalCyclicQuotient_card_eq_of_base_rows ord_p ord_q hN dim unit_p unit_q
      htab hB hcyc f dim2 count b_r j_r live base trace
  have hlow : le N (maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ∈ theory M x :=
    ipra_fact [hcard] => le_congr (.eqRefl N) hcard.eqSymm (le_refl N)
  exact blockShift_kummer_orbit_locks_residueTag ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω hlow pres_q t hr htag_one ha hb

/-- Table-free, `wf`-free, retraction-free, and `hlow`-free residue-tag orbit locking for
`canonicalBlockShiftOrder q.E B N q.d` when `kummerLagrangeInv` is integral. -/
theorem canonicalBlockShift_kummer_unimodular_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv B (regRep q.E q.d u₀) N q.d (N * q.d)) (N * q.d) one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := canonicalBlockShiftOrder q.E B N q.d
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_unimodular_orbit_locks_residueTag ord_q fldΩ hN2 unit_q htab hB hB_det
    iB hcyc wf hbase hroot left₀ hSig₀ hSigω iinv dim2 count b_r j_r live base trace
    pres_q t hr htag_one ha hb

/-- Kummer-twisted orbit locking on an abstract block-shift table `E` from the cleared
Kummer witness paired with one coprime auxiliary Lagrange pair `(α₂, δ₂, q₂)`. -/
theorem blockShift_kummer_coprime_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ α₂ δ₂ q₂ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale B (regRep q.E q.d u₀) N q.d (N * q.d)) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ (N * q.d) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * q.d) one ∈ theory M x)
    (hval₂ : let p := blockShiftOrderProgram E (N * q.d)
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p U k_p ν W F G
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one two) hN2
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [ord_q, fldΩ, hN, unit_q, htab, hB, hB_det, iB, hcyc, wf, hbase, hroot, left₀, hSig₀, hSigω]
    have commF := commAlg_stdCol_of_unit_is ord_q.andE₁.andE₁ unit_q
    have hB' : _ ⊢[PRAAx] inRegAlg q.E (stdCol q.d zero) q.d B :=
      matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    exact blockShift_orderData_of_base_kummer_twist commF fldΩ hN
      ord_q.andE₂.andE₂.andE₂.andE₂ (.eqRefl (N * q.d)) htab hB' hB_det ord_q.andE₂.andE₁ iB wf
      hbase hroot hcyc.andE₂.andE₂.andE₂ left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have f := blockShift_kummer_separates_of_coprime_aux ord_p ord_q hN2 dim unit_p unit_q
    htab hB hB_det hcyc hq₂ hcop iα₂ iδ₂ hval₂
  have hcard : ((maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ≐ N) ∈ theory M x :=
    blockShift_maximalCyclicQuotient_card_eq_of_base_rows ord_p ord_q hN dim unit_p unit_q
      htab hB hcyc f dim2 count b_r j_r live base trace
  have hlow : le N (maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ∈ theory M x :=
    ipra_fact [hcard] => le_congr (.eqRefl N) hcard.eqSymm (le_refl N)
  exact blockShift_kummer_orbit_locks_residueTag ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω hlow pres_q t hr htag_one ha hb

/-- Table-free, `wf`-free, retraction-free, and `hlow`-free residue-tag orbit locking for
`canonicalBlockShiftOrder q.E B N q.d` from the cleared Kummer witness paired with one
coprime auxiliary Lagrange pair `(α₂, δ₂, q₂)`. -/
theorem canonicalBlockShift_kummer_coprime_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ α₂ δ₂ q₂ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale B (regRep q.E q.d u₀) N q.d (N * q.d)) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ (N * q.d) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * q.d) one ∈ theory M x)
    (hval₂ : let p := canonicalBlockShiftOrder q.E B N q.d
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := canonicalBlockShiftOrder q.E B N q.d
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_coprime_orbit_locks_residueTag ord_q fldΩ hN2 unit_q htab hB hB_det
    iB hcyc wf hbase hroot left₀ hSig₀ hSigω hq₂ hcop iα₂ iδ₂ hval₂ dim2 count b_r j_r live
    base trace pres_q t hr htag_one ha hb

end OnePairAndCoprimeKummerOrbitLocking

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
