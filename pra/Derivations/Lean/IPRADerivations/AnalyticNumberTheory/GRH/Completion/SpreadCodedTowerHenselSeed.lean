import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedCyclotomicGramInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedHenselConvergence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedLatticeGeometry

/-!
# Coded Tower Hensel Seeds and Initial Defect Lift

Constructs the explicit self-adjoint scaled inverse `A` and scaled initial defect `E`
for general prime-power conductor lattices, ordinary conductor lattices, and the
room-guarded tower lattice `towerLattice s e`, bridging `SpreadCodedCyclotomicGramInverse`
into `SpreadCodedHenselConvergence`:
1. Bridges between `scalarCellsEqual`/`matrixProduct`/`integerCells` and
   `same`/`rightMap`/`matIntegral`, plus dimension-congruence transport.
2. Self-adjointness of `block`, `adjBlock`, `primeBlock`, `primeInv`, `ppForm`, `ppInv`,
   Kronecker products, and the iterated conductor matrices `iterForm`/`iterInv`, yielding the
   full self-adjoint scaled inverse package `general_lattice_inverse_pair`.
3. `p`-adic divisibility cancellation by `A * p^m` (`qIntegral_mul_inv_scaled`) and initial
   defect seed `henselSeedE`, `henselSeedC`, proving `coded_hensel_of_scaled_inverse` and
   arbitrary-precision `coded_hensel_of_scaled_inverse_at_precision`.
4. Instantiations for `generalLattice`, `ordinaryLattice`, and the room-guarded
   `towerLattice s e` (`tower_conductor_hensel_lift_of_room`,
   `tower_conductor_hensel_at_precision_of_room`) requiring only `prime p` and the room
   bound `succ (4 * φ(q)) ≤ p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerHenselSeed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalNormalForm (denominator_positive positive_integer_cancel)
open RationalGaussianEmbedding (embed scalarZero subst_embed embed_zero)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr canonical_unique represents represents_congr
   ofGaussian ofGaussian_canonical ofGaussian_represents qadd_canonical qmul_canonical qmul_represents
   subst_qzero subst_qadd subst_qmul subst_ofGaussian)
open GaussianRationalSyntheticDivision
  (qone qzero_canonical qone_canonical qadd_congr qmul_congr qsub_congr qmul_zero_left
   qmul_zero_right subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical qsub subst_qnegative subst_qsub)
open GaussianRationalConjugation
  (point point_congr point_canonical point_add point_mul point_zero point_one point_negative
   point_represents subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_zero natural_point_one natural_point_add natural_point_mul
   natural_point_represents subst_naturalPoint)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr recode_canonical subst_recode)
open GaussianRationalValueEquality
  (valueEqual value_equal_of_code value_equal_refl recode_equal_of_equal_values subst_valueEqual)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open ComplexLogarithmRemainder (re im code scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale re_one im_one)
open GaussianRationalFiberVandermonde (table table_lookup delta delta_canonical subst_table subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums
  (scalarData scalarBody scalar_body_at matrixProduct product_lookup subst_scalarData
   subst_matrixProduct)
open GaussianScalarDeterminant
  (scalarCellsEqual scalarRowEqual scalar_cell_at subst_scalarCellsEqual subst_scalarRowEqual)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup weight_upper subst_diagonal)
open GaussianScalarColumnSelection (cell_congr)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same row read flip chain pre post star reverse_product subst_same subst_row)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborOrdinaryBlock
  (lt_two_cases same_of_cells block block00 block01 block10 block11 subst_block)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor tower_conductor tower_totient degree_totient power_product)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId canonicalCells canonicalRow
   matAdd_at matSub_at matScale_at matId_at matAdd_congr matSub_congr matScale_congr
   matAdd_canonical matSub_canonical matScale_canonical matId_canonical rightMap_canonical
   canonical_at canonical_of_same same_refl rightMap_id_left rightMap_id_right
   matScale_mul matScale_one sameBit sameBit_of_same same_of_sameBit subst_sameBit
   adjoint_id self_adjoint_add self_adjoint_sub self_adjoint_scale
   subst_matAdd subst_matSub subst_matScale subst_matId subst_canonicalCells subst_canonicalRow)
open SpreadCodedHermitianNewton (qtwo qfour subst_qtwo subst_qfour)
open SpreadCodedPAdicIntegrality
  (sDivisible qDivisible qIntegral matDivisible matDivisibleRow matIntegral
   qDivisible_congr qDivisible_congr_exp qDivisible_mono qDivisible_of_represents
   qIntegral_congr qIntegral_qone qDivisible_qzero qDivisible_qadd qDivisible_qmul
   qIntegral_point sDivisible_congr sDivisible_zero_exp matDivisible_at matDivisible_congr_exp
   matDivisible_of_same matDivisible_mono matIntegral_of_divisible matDivisible_matSub
   matDivisible_matScale matIntegral_matId
   subst_qDivisible subst_qIntegral subst_matDivisible subst_matDivisibleRow subst_matIntegral)
open SpreadCodedHenselLift (henselF subst_henselF)
open SpreadCodedHenselConvergence
  (qIntegral_qfour coded_hensel_padic_lift coded_hensel_congruent_init)
open SpreadCodedLatticeGeometry
  (qDivisible_naturalPoint_prime qDivisible_mul_prime)
open SpreadCodedKroneckerDeterminant
  (isIntCell integerRow integerCells isIntCell_congr integerCells_at
   kron isKron kron_isKron isKron_at integerCells_of_isKron matrixProduct_kron_diagonal
   adjBlock block_mul_adjBlock integerCells_block integerCells_adjBlock
   subst_isIntCell subst_integerRow subst_integerCells subst_kron subst_isKron subst_adjBlock)
open SpreadCodedCyclotomicGramInverse
  (idMat scaleDiag subst_idMat subst_scaleDiag integerCells_idMat integerCells_scaleDiag
   delta_symm_eq primeBlock primeInv integerCells_primeBlock integerCells_primeInv
   primeBlock_at primeInv_at subst_primeBlock subst_primeInv
   ppForm ppInv subst_ppForm subst_ppInv integerCells_ppForm integerCells_ppInv
   iterWidth iterModulus iterForm iterInv iterInvSpec
   subst_iterWidth subst_iterModulus subst_iterForm subst_iterInv subst_iterInvSpec
   iterWidth_zero iterWidth_succ iterModulus_zero iterModulus_succ
   iterForm_zero iterForm_succ iterInv_zero iterInv_succ
   iter_spec ordinaryCycForm ordinaryLattice towerAlpha towerBeta towerLattice)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Representation Bridges and Dimension Congruence -/

private theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi, hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h] using [subst_qnegative]

theorem same_of_scalarCellsEqual {A B m : PTm n}
    (hEq : Γ ⊢[PRAAx] scalarCellsEqual A B m)
    (hA : Γ ⊢[PRAAx] canonicalCells A m m)
    (hB : Γ ⊢[PRAAx] canonicalCells B m m) :
    Γ ⊢[PRAAx] same A B m m := by
  unfold same row
  ipra_enter [hi, hj] with [hEq, hA, hB]
    using [subst_scalarCellsEqual, subst_canonicalCells, subst_cell]
  have hRecA := recode_eq _ (canonical_at hA hi hj)
  have hRecB := recode_eq _ (canonical_at hB hi hj)
  have hRecEq := recode_equal_of_equal_values _ _ (scalar_cell_at _ _ _ _ _ hEq hi hj)
  exact hRecA.eqSymm.eqTrans (hRecEq.eqTrans hRecB)

theorem rightMap_same_matrixProduct (A B m : PTm n) :
    Γ ⊢[PRAAx] same (rightMap A B m m m) (matrixProduct A B m) m m := by
  unfold same row
  ipra_enter [hi, hj] using [subst_rightMap, subst_matrixProduct]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (product_lookup _ _ _ _ _ hi hj).eqSymm

theorem matrixProduct_canonical (A B m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (matrixProduct A B m) m m :=
  canonical_of_same (flip (rightMap_same_matrixProduct A B m)) (rightMap_canonical A B m m m)

theorem diagonal_same_matScale_id (c m : PTm n) :
    Γ ⊢[PRAAx] same (diagonal c m m) (matScale c (matId m) m m) m m := by
  unfold same row
  ipra_enter [hi, hj] using [subst_diagonal, subst_matScale, subst_matId]
  have hD := (diagonal_lookup (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift m))
      (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper _ _ _ hi)).eqTrans (qmul_commutative _ _))
  have hS := (matScale_at (Syn.shift (Syn.shift c)) (matId (Syn.shift (Syn.shift m)))
      (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj).eqTrans
    (qmul_congr (.eqRefl _) (matId_at _ _ _ hi hj))
  exact hD.eqTrans hS.eqSymm

theorem diagonal_canonical (c m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (diagonal c m m) m m :=
  canonical_of_same (diagonal_same_matScale_id c m) (matScale_canonical c (matId m) m m)

theorem rightMap_scale_id_of_product_diagonal {A B c m : PTm n}
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct A B m) (diagonal c m m) m) :
    Γ ⊢[PRAAx] same (rightMap A B m m m) (matScale c (matId m) m m) m m :=
  chain (rightMap_same_matrixProduct A B m)
    (chain (same_of_scalarCellsEqual h (matrixProduct_canonical A B m) (diagonal_canonical c m))
      (diagonal_same_matScale_id c m))

theorem rightMap_commute_of_self_adjoint {G A δ N : PTm n}
    (hG : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N := by
  have h1 := chain (star hGA) (self_adjoint_scale hδ (adjoint_id N))
  have h2 := chain (reverse_product G A N N N) (chain (post (adjoint G N N) N hA) (pre A N hG))
  exact chain (flip h2) h1

theorem qIntegral_of_isIntCell {p q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qIntegral p q := by
  have hInt1 : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p (fstT q) :=
    .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr hq.andE₁.wk Prf.hyp0))
  have hs1 : Γ ⊢[PRAAx] sDivisible p zero (fstT q) := sDivisible_zero_exp hInt1
  have hE1 : Γ ⊢[PRAAx] sndT (embed (fstT q)) ≐ scalarZero := by
    unfold embed; exact snd_pair _ _
  have hE2 : Γ ⊢[PRAAx] sndT (embed scalarZero) ≐ scalarZero := by
    unfold embed; exact snd_pair _ _
  have hSnd : Γ ⊢[PRAAx] sndT q ≐ sndT (qzero : PTm n) :=
    (congrSnd hq.andE₂).eqTrans (hE1.eqTrans (hE2.eqSymm.eqTrans (congrSnd embed_zero)))
  have hs2 : Γ ⊢[PRAAx] sDivisible p zero (sndT q) :=
    sDivisible_congr p zero hSnd.eqSymm (qDivisible_qzero p zero hp).andE₂
  exact .andI hs1 hs2

theorem matIntegral_of_integerCells {p M m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] integerCells M m) :
    Γ ⊢[PRAAx] matIntegral p M m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hM] using [subst_prime, subst_integerCells]
  exact qIntegral_of_isIntCell hp (integerCells_at hM hi hj)

theorem same_congr_dim {A B M1 M2 N1 N2 : PTm n}
    (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same A B M1 N1) : Γ ⊢[PRAAx] same A B M2 N2 := by
  unfold same row
  ipra_enter [hi, hj] with [hM, hN, h] using [subst_same, subst_cell]
  exact read h (lt_congr (.eqRefl _) hM.eqSymm hi) (lt_congr (.eqRefl _) hN.eqSymm hj)

private theorem adjoint_congr_dim {A N1 N2 : PTm n} (hN : Γ ⊢[PRAAx] N1 ≐ N2) :
    Γ ⊢[PRAAx] adjoint A N1 N1 ≐ adjoint A N2 N2 := by
  ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2) with [.eqRefl A, hN] using [subst_adjoint]

private theorem rightMap_congr_dim {A B N1 N2 : PTm n} (hN : Γ ⊢[PRAAx] N1 ≐ N2) :
    Γ ⊢[PRAAx] rightMap A B N1 N1 N1 ≐ rightMap A B N2 N2 N2 := by
  ipra_congr (rightMap (var 0) (var 1) (var 2) (var 2) (var 2) : PTm 3)
    with [.eqRefl A, .eqRefl B, hN] using [subst_rightMap]

private theorem matScale_id_congr {δ1 δ2 N1 N2 : PTm n}
    (hδ : Γ ⊢[PRAAx] δ1 ≐ δ2) (hN : Γ ⊢[PRAAx] N1 ≐ N2) :
    Γ ⊢[PRAAx] matScale δ1 (matId N1) N1 N1 ≐ matScale δ2 (matId N2) N2 N2 := by
  ipra_congr (matScale (var 0) (matId (var 1)) (var 1) (var 1) : PTm 2)
    with [hδ, hN] using [subst_matScale, subst_matId]

theorem self_adjoint_congr_dim {A N1 N2 : PTm n} (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same (adjoint A N1 N1) A N1 N1) :
    Γ ⊢[PRAAx] same (adjoint A N2 N2) A N2 N2 :=
  chain (same_of_eq (adjoint_congr_dim hN.eqSymm)) (same_congr_dim hN hN h)

theorem rightMap_scale_id_congr {A B δ1 δ2 N1 N2 : PTm n}
    (hδ : Γ ⊢[PRAAx] δ1 ≐ δ2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] same (rightMap A B N1 N1 N1) (matScale δ1 (matId N1) N1 N1) N1 N1) :
    Γ ⊢[PRAAx] same (rightMap A B N2 N2 N2) (matScale δ2 (matId N2) N2 N2) N2 N2 :=
  chain (same_of_eq (rightMap_congr_dim hN.eqSymm))
    (chain (same_congr_dim hN hN h) (same_of_eq (matScale_id_congr hδ hN)))

theorem matIntegral_congr_dim {p A M1 M2 N1 N2 : PTm n}
    (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hN : Γ ⊢[PRAAx] N1 ≐ N2)
    (h : Γ ⊢[PRAAx] matIntegral p A M1 N1) :
    Γ ⊢[PRAAx] matIntegral p A M2 N2 := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hM, hN, h] using [subst_matDivisible, subst_matDivisibleRow, subst_qDivisible, subst_cell]
  exact matDivisible_at h (lt_congr (.eqRefl _) hM.eqSymm hi) (lt_congr (.eqRefl _) hN.eqSymm hj)

/-! ## Section 2: Self-Adjointness and Scaled Inverse Pairs for Conductor Lattices -/

theorem point_naturalPoint (a : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint a) ≐ naturalPoint a := by
  have hr := natural_point_represents (Γ := Γ) a
  refine canonical_unique _ _ _ one (point_canonical _) (ofGaussian_canonical _ _ (le_refl one))
    (le_refl one) (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ (le_refl one) hr)) hr
  apply equal_of_values <;> simp only [re_conjugate, im_conjugate, im_scale, im_one]
  ring

theorem point_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] point (ofGaussian oneCode d) ≐ ofGaussian oneCode d := by
  have hr := ofGaussian_represents (Γ := Γ) (oneCode : PTm n) d hd
  refine canonical_unique _ _ _ d (point_canonical _) (ofGaussian_canonical _ _ hd) hd
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ hd hr)) hr
  apply equal_of_values <;> simp only [re_conjugate, im_conjugate, im_one]
  ring

theorem point_qnegative_qone :
    Γ ⊢[PRAAx] point (qnegative (qone : PTm n)) ≐ qnegative qone :=
  (point_negative qone).eqTrans (qnegative_congr point_one)

private theorem l02 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
private theorem l12 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!

private theorem ne01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := by
  refine .impI ?_
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (le_refl one))

private theorem ne10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := by
  refine .impI ?_
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 (le_refl one))

private theorem adjBlock_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell adjBlock i j ≐
      RationalArithmetic.select (eqb i j) (qnegative (naturalPoint one))
        (RationalArithmetic.select i (naturalPoint (num 4620)) (naturalPoint two)) := by
  refine (table_lookup _ two two zero i j hi hj).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_eqb, subst_qnegative, subst_naturalPoint,
    PTm.subst_num, Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
    two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem adjBlock00 : Γ ⊢[PRAAx] cell adjBlock zero zero ≐ naturalPoint (num 4620) :=
  (adjBlock_at zero zero l02 l02).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

private theorem adjBlock01 : Γ ⊢[PRAAx] cell adjBlock zero one ≐ qnegative (naturalPoint one) :=
  (adjBlock_at zero one l02 l12).eqTrans
    (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne01))

private theorem adjBlock10 : Γ ⊢[PRAAx] cell adjBlock one zero ≐ qnegative (naturalPoint one) :=
  (adjBlock_at one zero l12 l02).eqTrans
    (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne10))

private theorem adjBlock11 : Γ ⊢[PRAAx] cell adjBlock one one ≐ naturalPoint two :=
  (adjBlock_at one one l12 l12).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl one))).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

theorem self_adjoint_block : Γ ⊢[PRAAx] same (adjoint block two two) block two two :=
  same_of_cells
    ((adjoint_at block two two zero zero l02 l02).eqTrans
      ((point_congr block00).eqTrans ((point_naturalPoint two).eqTrans block00.eqSymm)))
    ((adjoint_at block two two one zero l12 l02).eqTrans
      ((point_congr block10).eqTrans ((point_naturalPoint one).eqTrans block01.eqSymm)))
    ((adjoint_at block two two zero one l02 l12).eqTrans
      ((point_congr block01).eqTrans ((point_naturalPoint one).eqTrans block10.eqSymm)))
    ((adjoint_at block two two one one l12 l12).eqTrans
      ((point_congr block11).eqTrans ((point_naturalPoint (num 4620)).eqTrans block11.eqSymm)))

theorem self_adjoint_adjBlock : Γ ⊢[PRAAx] same (adjoint adjBlock two two) adjBlock two two :=
  same_of_cells
    ((adjoint_at adjBlock two two zero zero l02 l02).eqTrans
      ((point_congr adjBlock00).eqTrans ((point_naturalPoint (num 4620)).eqTrans adjBlock00.eqSymm)))
    ((adjoint_at adjBlock two two one zero l12 l02).eqTrans
      ((point_congr adjBlock10).eqTrans ((point_negative (naturalPoint one)).eqTrans
        ((qnegative_congr (point_naturalPoint one)).eqTrans adjBlock01.eqSymm))))
    ((adjoint_at adjBlock two two zero one l02 l12).eqTrans
      ((point_congr adjBlock01).eqTrans ((point_negative (naturalPoint one)).eqTrans
        ((qnegative_congr (point_naturalPoint one)).eqTrans adjBlock10.eqSymm))))
    ((adjoint_at adjBlock two two one one l12 l12).eqTrans
      ((point_congr adjBlock11).eqTrans ((point_naturalPoint two).eqTrans adjBlock11.eqSymm)))

theorem self_adjoint_diagonal {c m : PTm n} (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] same (adjoint (diagonal c m m) m m) (diagonal c m m) m m := by
  unfold same row
  ipra_enter [hi, hj] with [hc] using [subst_adjoint, subst_diagonal, subst_point]
  let c' := Syn.shift (Syn.shift c)
  let m' := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m' :: lt (var 1) m' :: Γ.map (Fm.shift ∘ Fm.shift)
  have hji := (diagonal_lookup c' m' m' (var 0) (var 1) hj hi).eqTrans
    ((qmul_congr (.eqRefl _) (weight_upper c' m' (var 0) hj)).eqTrans
      (qmul_congr (delta_symm_eq (var 0) (var 1)) (.eqRefl _)))
  have hij := (diagonal_lookup c' m' m' (var 1) (var 0) hi hj).eqTrans
    (qmul_congr (.eqRefl _) (weight_upper c' m' (var 1) hi))
  have hPt : Δ ⊢[PRAAx] point (qmul (delta (var 1) (var 0)) c') ≐ qmul (delta (var 1) (var 0)) c' := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have hD : ((var 1 ≐ var 0) :: Δ) ⊢[PRAAx] qmul (delta (var 1) (var 0)) c' ≐ c' :=
        (qmul_congr (delta_equal (var 1) (var 0) Prf.hyp0) (.eqRefl c')).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right c' (canonical_congr hc.eqSymm.wk (point_canonical c'))))
      exact (point_congr hD).eqTrans (hc.wk.eqTrans hD.eqSymm)
    · have hD : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx] qmul (delta (var 1) (var 0)) c' ≐ qzero :=
        (qmul_congr (delta_unequal (var 1) (var 0) Prf.hyp0) (.eqRefl c')).eqTrans (qmul_zero_left c')
      exact (point_congr hD).eqTrans (point_zero.eqTrans hD.eqSymm)
  exact (adjoint_at (diagonal c' m' m') m' m' (var 0) (var 1) hj hi).eqTrans
    ((point_congr hji).eqTrans (hPt.eqTrans hij.eqSymm))

theorem self_adjoint_idMat (m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (idMat m) m m) (idMat m) m m :=
  self_adjoint_diagonal point_one

theorem self_adjoint_scaleDiag (m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (scaleDiag m) m m) (scaleDiag m) m m :=
  self_adjoint_diagonal (point_naturalPoint m)

theorem self_adjoint_primeBlock (p : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (primeBlock p) (pred p) (pred p)) (primeBlock p) (pred p) (pred p) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_primeBlock, PTm.subst_pred]
  let p' := Syn.shift (Syn.shift p)
  let Δ := lt (var 0) (pred p') :: lt (var 1) (pred p') :: Γ.map (Fm.shift ∘ Fm.shift)
  have hAdj := adjoint_at (primeBlock p') (pred p') (pred p') (var 0) (var 1) hj hi
  have hji := primeBlock_at p' (var 0) (var 1) hj hi
  have hij := primeBlock_at p' (var 1) (var 0) hi hj
  refine hAdj.eqTrans ((point_congr hji).eqTrans (Prf.eqTrans ?_ hij.eqSymm))
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have h1 := sel_one (Γ := (var 1 ≐ var 0) :: Δ) (a := naturalPoint (pred p')) (d := qnegative qone)
      (eqb_of_eq Prf.hyp0.eqSymm)
    have h2 := sel_one (Γ := (var 1 ≐ var 0) :: Δ) (a := naturalPoint (pred p')) (d := qnegative qone)
      (eqb_of_eq Prf.hyp0)
    exact (point_congr h1).eqTrans ((point_naturalPoint (pred p')).eqTrans h2.eqSymm)
  · have hne : neg (var 1 ≐ var 0) :: Δ ⊢[PRAAx] neg (var 0 ≐ var 1) := Order.ne_symm Prf.hyp0
    have h1 := sel_zero (Γ := neg (var 1 ≐ var 0) :: Δ) (a := naturalPoint (pred p')) (d := qnegative qone)
      (eqb_of_ne hne)
    have h2 := sel_zero (Γ := neg (var 1 ≐ var 0) :: Δ) (a := naturalPoint (pred p')) (d := qnegative qone)
      (eqb_of_ne Prf.hyp0)
    exact (point_congr h1).eqTrans (point_qnegative_qone.eqTrans h2.eqSymm)

theorem self_adjoint_primeInv (p : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (primeInv p) (pred p) (pred p)) (primeInv p) (pred p) (pred p) := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_primeInv, PTm.subst_pred]
  let p' := Syn.shift (Syn.shift p)
  let Δ := lt (var 0) (pred p') :: lt (var 1) (pred p') :: Γ.map (Fm.shift ∘ Fm.shift)
  have hAdj := adjoint_at (primeInv p') (pred p') (pred p') (var 0) (var 1) hj hi
  have hji := primeInv_at p' (var 0) (var 1) hj hi
  have hij := primeInv_at p' (var 1) (var 0) hi hj
  have hPtDelta : Δ ⊢[PRAAx] point (delta (var 0) (var 1)) ≐ delta (var 0) (var 1) := by
    refine .orE (eq_or_ne (var 0) (var 1)) ?_ ?_
    · exact (point_congr (delta_equal (var 0) (var 1) Prf.hyp0)).eqTrans
        (point_one.eqTrans (delta_equal (var 0) (var 1) Prf.hyp0).eqSymm)
    · exact (point_congr (delta_unequal (var 0) (var 1) Prf.hyp0)).eqTrans
        (point_zero.eqTrans (delta_unequal (var 0) (var 1) Prf.hyp0).eqSymm)
  exact hAdj.eqTrans ((point_congr hji).eqTrans ((point_add _ _).eqTrans
    ((qadd_congr (hPtDelta.eqTrans (delta_symm_eq (var 0) (var 1))) point_one).eqTrans hij.eqSymm)))

private theorem lt_factor_right {r m1 m2 : PTm n} (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) :
    Γ ⊢[PRAAx] m2 ≐ succ (pred m2) := by
  refine .orE (zero_or_succ m2) ?_ Prf.hyp0
  have hm0 : (m2 ≐ zero) :: Γ ⊢[PRAAx] lt r zero :=
    lt_congr (.eqRefl r)
      ((by ipra_congr (var 0 * var 1 : PTm 2) with [.eqRefl m1, Prf.hyp0] :
        (m2 ≐ zero) :: Γ ⊢[PRAAx] m1 * m2 ≐ m1 * zero).eqTrans (mul_zero m1))
      hr.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le r) hm0))

theorem self_adjoint_kron {K A B m1 m2 : PTm n}
    (hK : Γ ⊢[PRAAx] isKron K A B m1 m1 m2 m2)
    (hA : Γ ⊢[PRAAx] same (adjoint A m1 m1) A m1 m1)
    (hB : Γ ⊢[PRAAx] same (adjoint B m2 m2) B m2 m2) :
    Γ ⊢[PRAAx] same (adjoint K (m1 * m2) (m1 * m2)) K (m1 * m2) (m1 * m2) := by
  unfold same row
  ipra_enter [hi, hj] with [hK, hA, hB]
    using [subst_same, subst_adjoint, PTm.subst_mul, subst_isKron]
  let K' := Syn.shift (Syn.shift K)
  let A' := Syn.shift (Syn.shift A)
  let B' := Syn.shift (Syn.shift B)
  let m1' := Syn.shift (Syn.shift m1)
  let m2' := Syn.shift (Syn.shift m2)
  have hm2 : _ ⊢[PRAAx] m2' ≐ succ (pred m2') := lt_factor_right hi
  have hdi := div_mod_at (x := var 1) hm2
  have hdj := div_mod_at (x := var 0) hm2
  have hqi := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have hqj := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have hAdjK := adjoint_at K' (m1' * m2') (m1' * m2') (var 0) (var 1) hj hi
  have hKji := isKron_at hK hj hi
  have hKij := isKron_at hK hi hj
  have hAdjA := (adjoint_at A' m1' m1' (quo (var 0) m2') (quo (var 1) m2') hqj hqi).eqSymm.eqTrans
    (read hA hqi hqj)
  have hAdjB := (adjoint_at B' m2' m2' (rem (var 0) m2') (rem (var 1) m2') hdj.andE₂ hdi.andE₂).eqSymm.eqTrans
    (read hB hdi.andE₂ hdj.andE₂)
  exact hAdjK.eqTrans ((point_congr hKji).eqTrans
    ((point_mul _ _).eqTrans ((qmul_congr hAdjA hAdjB).eqTrans hKij.eqSymm)))

theorem self_adjoint_ppForm (p e : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (ppForm p e) (pw p e * pred p) (pw p e * pred p))
      (ppForm p e) (pw p e * pred p) (pw p e * pred p) :=
  self_adjoint_kron (kron_isKron _ _ _ _ _ _) (self_adjoint_scaleDiag _) (self_adjoint_primeBlock p)

theorem self_adjoint_ppInv (p e : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (ppInv p e) (pw p e * pred p) (pw p e * pred p))
      (ppInv p e) (pw p e * pred p) (pw p e * pred p) :=
  self_adjoint_kron (kron_isKron _ _ _ _ _ _) (self_adjoint_idMat _) (self_adjoint_primeInv p)

private def iterSelfAdjointBit (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  sameBit (adjoint (iterForm P E k x) (iterWidth P E k x) (iterWidth P E k x))
    (iterForm P E k x) (iterWidth P E k x) (iterWidth P E k x) ≐ one ⋏
  sameBit (adjoint (iterInv P E k x) (iterWidth P E k x) (iterWidth P E k x))
    (iterInv P E k x) (iterWidth P E k x) (iterWidth P E k x) ≐ one

ipra_subst iterSelfAdjointBit [subst_sameBit, subst_adjoint, subst_iterForm, subst_iterInv,
  subst_iterWidth]

private theorem iterSelfAdjointBit_QF (P E : PTm 2) (k x : PTm n) :
    (iterSelfAdjointBit P E k x).QF :=
  ⟨trivial, trivial⟩

private theorem iterSelfAdjoint_zero (P E : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] iterSelfAdjointBit P E zero x := by
  have hw0 := iterWidth_zero (Γ := Γ) P E x
  have hc0 := iterForm_zero (Γ := Γ) P E x
  have hg0 := iterInv_zero (Γ := Γ) P E x
  have hAdjC : Γ ⊢[PRAAx] adjoint (idMat one) one one ≐
      adjoint (iterForm P E zero x) (iterWidth P E zero x) (iterWidth P E zero x) := by
    ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2) with [hc0.eqSymm, hw0.eqSymm] using [subst_adjoint]
  have hAdjG : Γ ⊢[PRAAx] adjoint (idMat one) one one ≐
      adjoint (iterInv P E zero x) (iterWidth P E zero x) (iterWidth P E zero x) := by
    ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2) with [hg0.eqSymm, hw0.eqSymm] using [subst_adjoint]
  have hC : Γ ⊢[PRAAx] same (adjoint (iterForm P E zero x) (iterWidth P E zero x) (iterWidth P E zero x))
      (iterForm P E zero x) (iterWidth P E zero x) (iterWidth P E zero x) :=
    chain (same_of_eq hAdjC.eqSymm)
      (chain (same_congr_dim hw0.eqSymm hw0.eqSymm (self_adjoint_idMat one)) (same_of_eq hc0.eqSymm))
  have hG : Γ ⊢[PRAAx] same (adjoint (iterInv P E zero x) (iterWidth P E zero x) (iterWidth P E zero x))
      (iterInv P E zero x) (iterWidth P E zero x) (iterWidth P E zero x) :=
    chain (same_of_eq hAdjG.eqSymm)
      (chain (same_congr_dim hw0.eqSymm hw0.eqSymm (self_adjoint_idMat one)) (same_of_eq hg0.eqSymm))
  exact .andI (sameBit_of_same hC) (sameBit_of_same hG)

private theorem iterSelfAdjoint_step (P E : PTm 2) (k x : PTm n)
    (hih : Γ ⊢[PRAAx] iterSelfAdjointBit P E k x) :
    Γ ⊢[PRAAx] iterSelfAdjointBit P E (succ k) x := by
  let p := inst2 P k x
  let e := inst2 E k x
  let w := iterWidth P E k x
  let w' := pw p e * pred p
  let wNext := iterWidth P E (succ k) x
  have hC_k := same_of_sameBit hih.andE₁
  have hG_k := same_of_sameBit hih.andE₂
  have hwStep := iterWidth_succ (Γ := Γ) P E k x
  have hCStep := iterForm_succ (Γ := Γ) P E k x
  have hGStep := iterInv_succ (Γ := Γ) P E k x
  have hKronC := kron_isKron (Γ := Γ) (iterForm P E k x) (ppForm p e) w w w' w'
  have hKronG := kron_isKron (Γ := Γ) (iterInv P E k x) (ppInv p e) w w w' w'
  have hNextC0 := self_adjoint_kron hKronC hC_k (self_adjoint_ppForm p e)
  have hNextG0 := self_adjoint_kron hKronG hG_k (self_adjoint_ppInv p e)
  have hAdjC : Γ ⊢[PRAAx] adjoint (kron (iterForm P E k x) (ppForm p e) w w w' w') (w * w') (w * w') ≐
      adjoint (iterForm P E (succ k) x) wNext wNext := by
    ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2) with [hCStep.eqSymm, hwStep.eqSymm] using [subst_adjoint]
  have hAdjG : Γ ⊢[PRAAx] adjoint (kron (iterInv P E k x) (ppInv p e) w w w' w') (w * w') (w * w') ≐
      adjoint (iterInv P E (succ k) x) wNext wNext := by
    ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2) with [hGStep.eqSymm, hwStep.eqSymm] using [subst_adjoint]
  have hNextC := chain (same_of_eq hAdjC.eqSymm)
    (chain (same_congr_dim hwStep.eqSymm hwStep.eqSymm hNextC0) (same_of_eq hCStep.eqSymm))
  have hNextG := chain (same_of_eq hAdjG.eqSymm)
    (chain (same_congr_dim hwStep.eqSymm hwStep.eqSymm hNextG0) (same_of_eq hGStep.eqSymm))
  exact .andI (sameBit_of_same hNextC) (sameBit_of_same hNextG)

theorem self_adjoint_iter (P E : PTm 2) (L x : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (iterForm P E L x) (iterWidth P E L x) (iterWidth P E L x))
        (iterForm P E L x) (iterWidth P E L x) (iterWidth P E L x) ⋏
      same (adjoint (iterInv P E L x) (iterWidth P E L x) (iterWidth P E L x))
        (iterInv P E L x) (iterWidth P E L x) (iterWidth P E L x) := by
  have all : Γ ⊢[PRAAx] .all (iterSelfAdjointBit P E (var 0) (Syn.shift x)) := by
    ipra_qfind (iterSelfAdjointBit_QF _ _ _ _) [subst_iterSelfAdjointBit]
    · exact iterSelfAdjoint_zero P E x
    · exact iterSelfAdjoint_step P E (var 0) (Syn.shift x) Prf.hyp0
  have hL : Γ ⊢[PRAAx] iterSelfAdjointBit P E L x := by
    ipra_simpa_inst [subst_iterSelfAdjointBit] using all.allE L
  exact .andI (same_of_sameBit hL.andE₁) (same_of_sameBit hL.andE₂)

def generalLattice (P E : PTm 2) (L x : PTm n) : PTm n :=
  kron block (iterForm P E L x) two two (iterWidth P E L x) (iterWidth P E L x)

def generalLatticeInv (P E : PTm 2) (L x : PTm n) : PTm n :=
  kron adjBlock (iterInv P E L x) two two (iterWidth P E L x) (iterWidth P E L x)

def ordinaryLatticeInv (α β : PTm 1) (x : PTm n) : PTm n :=
  generalLatticeInv bases (exponents α β) (num 5) x

def towerLatticeInv (s e : PTm n) : PTm n :=
  ordinaryLatticeInv towerAlpha towerBeta (pairT s e)

ipra_subst generalLattice [subst_kron, subst_block, subst_iterForm, subst_iterWidth]
ipra_subst generalLatticeInv [subst_kron, subst_adjBlock, subst_iterInv, subst_iterWidth]
ipra_subst ordinaryLatticeInv [subst_generalLatticeInv]
ipra_subst towerLatticeInv [subst_ordinaryLatticeInv, subst_pairT]

theorem general_lattice_inverse_pair (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    let K := generalLattice P E L x
    let A := generalLatticeInv P E L x
    let N := two * iterWidth P E L x
    let d := num 9239 * iterModulus P E L x
    Γ ⊢[PRAAx]
      le one d ⋏
      (integerCells K N ⋏
       (integerCells A N ⋏
        (same (adjoint K N N) K N N ⋏
         (same (adjoint A N N) A N N ⋏
          (same (rightMap K A N N N) (matScale (naturalPoint d) (matId N) N N) N N ⋏
           same (rightMap A K N N N) (matScale (naturalPoint d) (matId N) N N) N N))))) := by
  let w := iterWidth P E L x
  let q := iterModulus P E L x
  let C := iterForm P E L x
  let G := iterInv P E L x
  let K := generalLattice P E L x
  let A := generalLatticeInv P E L x
  let N := two * w
  let d := num 9239 * q
  have hSpec := iter_spec P E L x hBases
  have hPosQ : Γ ⊢[PRAAx] le one q := hSpec.andE₂.andE₁
  have hPosD : Γ ⊢[PRAAx] le one d := Common.one_le_mul _ _ (by ipra_le!) hPosQ
  have hIntC : Γ ⊢[PRAAx] integerCells C w := hSpec.andE₂.andE₂.andE₁
  have hIntG : Γ ⊢[PRAAx] integerCells G w := hSpec.andE₂.andE₂.andE₂.andE₁
  have hProdCG : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct C G w) (diagonal (naturalPoint q) w w) w :=
    hSpec.andE₂.andE₂.andE₂.andE₂.andE₂
  have hKronK := kron_isKron (Γ := Γ) block C two two w w
  have hKronA := kron_isKron (Γ := Γ) adjBlock G two two w w
  have hIntK := integerCells_of_isKron hKronK integerCells_block hIntC
  have hIntA := integerCells_of_isKron hKronA integerCells_adjBlock hIntG
  have hSA := self_adjoint_iter (Γ := Γ) P E L x
  have hSAK := self_adjoint_kron hKronK self_adjoint_block hSA.andE₁
  have hSAA := self_adjoint_kron hKronA self_adjoint_adjBlock hSA.andE₂
  have hProd := matrixProduct_kron_diagonal hKronK hKronA block_mul_adjBlock hProdCG
  have hKA := rightMap_scale_id_of_product_diagonal hProd
  have hAK := rightMap_commute_of_self_adjoint hSAK hSAA (point_naturalPoint d) hKA
  exact .andI hPosD (.andI hIntK (.andI hIntA (.andI hSAK (.andI hSAA (.andI hKA hAK)))))

/-! ## Section 3: Initial Hensel Defect Seed and General Scaled-Inverse Lift -/

private noncomputable def divQuot (d x : PTm n) : ZT n :=
  let qn := quo (zabs (numeratorOf x)) d
  ⟨RationalArithmetic.select (sg (monus (numeratorOf x).pos (numeratorOf x).neg)) zero qn,
   RationalArithmetic.select (sg (monus (numeratorOf x).pos (numeratorOf x).neg)) qn zero⟩

private theorem eq_mul_divQuot {d x : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hdiv : Γ ⊢[PRAAx] dvd d (zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf x) (ZT.ofNat d * divQuot d x) := by
  let a := numeratorOf x
  let qn := quo (zabs a) d
  have hpDiv : Γ ⊢[PRAAx] zabs a ≐ d * qn :=
    (Prf.andE₁ (div_mod_at (x := zabs a) hd)).eqTrans ((congrAdd (.eqRefl _) hdiv).eqTrans (add_zero _))
  refine .orE (lt_or_le a.neg a.pos) ?_ ?_
  · have hSg : (lt a.neg a.pos :: Γ) ⊢[PRAAx] sg (monus a.pos a.neg) ≐ one := sg_lt Prf.hyp0
    have hPos : (lt a.neg a.pos :: Γ) ⊢[PRAAx] (divQuot d x).pos ≐ qn :=
      RationalArithmetic.select_one _ _ _ hSg
    have hNeg : (lt a.neg a.pos :: Γ) ⊢[PRAAx] (divQuot d x).neg ≐ zero :=
      RationalArithmetic.select_one _ _ _ hSg
    have hLe : (lt a.neg a.pos :: Γ) ⊢[PRAAx] le a.neg a.pos := le_of_lt Prf.hyp0
    have hAbsA : (lt a.neg a.pos :: Γ) ⊢[PRAAx] monus a.pos a.neg ≐ d * qn :=
      ((congrAdd (.eqRefl (monus a.pos a.neg)) hLe).eqTrans (add_zero _)).eqSymm.eqTrans hpDiv.wk
    have hAddA : (lt a.neg a.pos :: Γ) ⊢[PRAAx] a.pos ≐ a.neg + d * qn :=
      (eq_add_of_le hLe).eqTrans (congrAdd (.eqRefl _) hAbsA)
    apply ZT.derive
    have ep := natEq hPos
    have en := natEq hNeg
    have ea := natEq hAddA
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_zero, map_add, map_mul, map_zero] at ep en ea ⊢
    linear_combination ea + Groth.ι (IPRA.Q.mk _ d) * (en - ep)
  · have hSg : (le a.pos a.neg :: Γ) ⊢[PRAAx] sg (monus a.pos a.neg) ≐ zero := sg_le Prf.hyp0
    have hPos : (le a.pos a.neg :: Γ) ⊢[PRAAx] (divQuot d x).pos ≐ zero :=
      RationalArithmetic.select_zero _ _ _ hSg
    have hNeg : (le a.pos a.neg :: Γ) ⊢[PRAAx] (divQuot d x).neg ≐ qn :=
      RationalArithmetic.select_zero _ _ _ hSg
    have hAbsA : (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.neg a.pos ≐ d * qn :=
      ((congrAdd (Prf.hyp0 : (le a.pos a.neg :: Γ) ⊢[PRAAx] le a.pos a.neg)
        (.eqRefl (monus a.neg a.pos))).eqTrans (zero_add _)).eqSymm.eqTrans hpDiv.wk
    have hAddA : (le a.pos a.neg :: Γ) ⊢[PRAAx] a.neg ≐ a.pos + d * qn :=
      (eq_add_of_le Prf.hyp0).eqTrans (congrAdd (.eqRefl _) hAbsA)
    apply ZT.derive
    have ep := natEq hPos
    have en := natEq hNeg
    have ea := natEq hAddA
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_zero, map_add, map_mul, map_zero] at ep en ea ⊢
    linear_combination -ea + Groth.ι (IPRA.Q.mk _ d) * (en - ep)

theorem qIntegral_mul_inv_scaled {p A m q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] le one A)
    (hndA : Γ ⊢[PRAAx] neg (dvd p A)) (hq : Γ ⊢[PRAAx] qDivisible p m q) :
    Γ ⊢[PRAAx] qIntegral p (qmul (ofGaussian oneCode (A * pw p m)) q) := by
  let P := pw p m
  let x := fstT q
  let y := sndT q
  let D₁ := denominatorOf x
  let D₂ := denominatorOf y
  let D := D₁ * D₂
  let invAP := ofGaussian oneCode (A * P)
  let b₁ := divQuot P x
  let b₂ := divQuot P y
  let b := code (b₁ * ZT.ofNat D₂) (b₂ * ZT.ofNat D₁)
  have hpPos := Common.pos_of_two_le hp.andE₁
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hPPos : Γ ⊢[PRAAx] P ≐ succ (pred P) := pw_pos' hpPos m
  have hP1 : Γ ⊢[PRAAx] le one P := pw_one_le hp1 m
  have hAP1 : Γ ⊢[PRAAx] le one (A * P) := Common.one_le_mul _ _ hA hP1
  have hD₁ : Γ ⊢[PRAAx] le one D₁ := denominator_positive x
  have hD₂ : Γ ⊢[PRAAx] le one D₂ := denominator_positive y
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hD₁ hD₂
  have hAD : Γ ⊢[PRAAx] le one (A * D) := Common.one_le_mul _ _ hA hD
  have hndAD : Γ ⊢[PRAAx] neg (dvd p (A * D)) :=
    .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hndA.wk.wk Prf.hyp0)
      (.orE (euclid_lemma_at hp.wk.wk Prf.hyp0) (.impE hq.andE₁.andE₁.wk.wk.wk Prf.hyp0)
        (.impE hq.andE₂.andE₁.wk.wk.wk Prf.hyp0)))
  have hs1 := eq_mul_divQuot hPPos hq.andE₁.andE₂
  have hs2 := eq_mul_divQuot hPPos hq.andE₂.andE₂
  have hrep_inv : Γ ⊢[PRAAx] represents invAP oneCode (A * P) := ofGaussian_represents oneCode (A * P) hAP1
  have hrep_q : Γ ⊢[PRAAx] represents q (code (numeratorOf x * ZT.ofNat D₂) (numeratorOf y * ZT.ofNat D₁)) D := by
    refine .andI ?_ ?_
    · apply ZT.derive
      dsimp only [D, D₁, D₂, x, y]
      simp only [eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
    · apply ZT.derive
      dsimp only [D, D₁, D₂, x, y]
      simp only [eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
  have hProd := qmul_represents invAP q oneCode _ (A * P) D hAP1 hD hrep_inv hrep_q
  have hScaleEq : Γ ⊢[PRAAx]
      equal (ComplexLogarithmRemainder.mul oneCode (code (numeratorOf x * ZT.ofNat D₂) (numeratorOf y * ZT.ofNat D₁)))
        (scale P b) := by
    apply equal_of_values
    · have ex := ZT.toZ_eq hs1
      dsimp only [b, b₁, x]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ex
      simp only [GaussianRootAlgebra.re_mul, re_one, im_one, re_scale, eval_re_code, eval_im_code,
        ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination ex * Groth.ι (IPRA.Q.mk Γ D₂)
    · have ey := ZT.toZ_eq hs2
      dsimp only [b, b₂, y]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ey
      simp only [GaussianRootAlgebra.im_mul, re_one, im_one, im_scale, eval_re_code, eval_im_code,
        ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination ey * Groth.ι (IPRA.Q.mk Γ D₁)
  have hRepScaled := represents_congr (.eqRefl (qmul invAP q)) hScaleEq (.eqRefl ((A * P) * D)) hProd
  have hRepFinal : Γ ⊢[PRAAx] represents (qmul invAP q) b (A * D) := by
    refine .andI ?_ ?_
    · apply positive_integer_cancel P _ _ hP1
      have eh := ZT.toZ_eq hRepScaled.andE₁
      apply ZT.derive
      simp only [re_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at eh ⊢
      linear_combination eh
    · apply positive_integer_cancel P _ _ hP1
      have eh := ZT.toZ_eq hRepScaled.andE₂
      apply ZT.derive
      simp only [im_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at eh ⊢
      linear_combination eh
  have hzRe : Γ ⊢[PRAAx] dvd (pw p zero) (zabs (re b)) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  have hzIm : Γ ⊢[PRAAx] dvd (pw p zero) (zabs (im b)) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  exact qDivisible_of_represents hp (qmul_canonical _ _) hAD hndAD hzRe hzIm hRepFinal

theorem qDivisible_naturalPoint_pow {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (m : PTm n) :
    Γ ⊢[PRAAx] qDivisible p m (naturalPoint (pw p m)) := by
  have hp_sh : Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift
  have all : Γ ⊢[PRAAx] .all (qDivisible (Syn.shift p) (var 0) (naturalPoint (pw (Syn.shift p) (var 0)))) := by
    ipra_qfind (SpreadCodedPAdicIntegrality.qDivisible_QF _ _ _)
      [subst_qDivisible, subst_naturalPoint, pw, subst_ap2]
    · have h0 : Γ ⊢[PRAAx] naturalPoint one ≐ naturalPoint (pw p zero) := by
        ipra_congr (naturalPoint (var 0) : PTm 1) with [(pw_zero p).eqSymm] using [subst_naturalPoint]
      exact qDivisible_congr p zero (h0.eqSymm.eqTrans natural_point_one).eqSymm (qIntegral_qone p hp)
    · have hPow : (qDivisible (Syn.shift p) (var 0) (naturalPoint (pw (Syn.shift p) (var 0))) ::
            Γ.map Fm.shift) ⊢[PRAAx]
          naturalPoint (pw (Syn.shift p) (succ (var 0))) ≐
            naturalPoint (pw (Syn.shift p) (var 0) * Syn.shift p) := by
        ipra_congr (naturalPoint (var 0) : PTm 1) with [pw_succ (Syn.shift p) (var 0)]
          using [subst_naturalPoint]
      have hMul := (hPow.eqTrans (natural_point_mul (pw (Syn.shift p) (var 0)) (Syn.shift p)).eqSymm).eqTrans
        (qmul_commutative (naturalPoint (pw (Syn.shift p) (var 0))) (naturalPoint (Syn.shift p)))
      exact qDivisible_congr (Syn.shift p) (succ (var 0)) hMul.eqSymm
        (qDivisible_mul_prime hp_sh.wk Prf.hyp0)
  ipra_simpa_inst [subst_qDivisible, subst_naturalPoint, pw, subst_ap2] using all.allE m

theorem qfour_eq_naturalPoint_four :
    Γ ⊢[PRAAx] (qfour : PTm n) ≐ naturalPoint (num 4) := by
  have h1 : Γ ⊢[PRAAx] naturalPoint (one : PTm n) ≐ qone := natural_point_one
  have h2a : Γ ⊢[PRAAx] naturalPoint (two : PTm n) ≐ naturalPoint (one + one) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [(by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one)]
      using [subst_naturalPoint]
  have h2 : Γ ⊢[PRAAx] naturalPoint (two : PTm n) ≐ qtwo :=
    h2a.eqTrans ((natural_point_add one one).eqSymm.eqTrans (qadd_congr h1 h1))
  have h4a : Γ ⊢[PRAAx] naturalPoint (num 4 : PTm n) ≐ naturalPoint (two + two) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [(by ipra_ring : Γ ⊢[PRAAx] num 4 ≐ two + two)]
      using [subst_naturalPoint]
  have h4 : Γ ⊢[PRAAx] naturalPoint (num 4 : PTm n) ≐ qfour :=
    h4a.eqTrans ((natural_point_add two two).eqSymm.eqTrans (qadd_congr h2 h2))
  exact h4.eqSymm

theorem qmul_naturalPoint_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (naturalPoint d) (ofGaussian oneCode d) ≐ qone := by
  have hr1 := natural_point_represents (Γ := Γ) d
  have hr2 := ofGaussian_represents (Γ := Γ) (oneCode : PTm n) d hd
  have hProd := qmul_represents (naturalPoint d) (ofGaussian oneCode d) (scale d oneCode) oneCode
    one d (le_refl one) hd hr1 hr2
  have hScaleEq : Γ ⊢[PRAAx]
      equal (ComplexLogarithmRemainder.mul (scale d oneCode) oneCode) (scale d oneCode) := by
    apply equal_of_values <;> simp [GaussianRootAlgebra.re_mul, GaussianRootAlgebra.im_mul,
      re_one, im_one, re_scale, im_scale]
  have hRepScaled := represents_congr (.eqRefl (qmul (naturalPoint d) (ofGaussian oneCode d)))
    hScaleEq (one_mul d) hProd
  have hRepFinal : Γ ⊢[PRAAx] represents (qmul (naturalPoint d) (ofGaussian oneCode d)) oneCode one := by
    refine .andI ?_ ?_
    · apply positive_integer_cancel d _ _ hd
      have eh := ZT.toZ_eq hRepScaled.andE₁
      apply ZT.derive
      simp only [re_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at eh ⊢
      linear_combination eh
    · apply positive_integer_cancel d _ _ hd
      have eh := ZT.toZ_eq hRepScaled.andE₂
      apply ZT.derive
      simp only [im_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at eh ⊢
      linear_combination eh
  exact canonical_unique _ _ _ one (qmul_canonical _ _) qone_canonical (le_refl one)
    hRepFinal (ofGaussian_represents _ _ (le_refl one))

def henselSeedE (p d m G' G F N : PTm n) : PTm n :=
  matScale (ofGaussian oneCode (num 4 * d * pw p m)) (matSub (pull G' F N) G N N) N N

def henselSeedC (p m : PTm n) : PTm n := naturalPoint (pw p m)

def henselLiftOfApprox (p d m A G' G F N k : PTm n) : PTm n :=
  henselF A F (henselSeedE p d m G' G F N) (henselSeedC p m) N k

ipra_subst henselSeedE [subst_matScale, subst_ofGaussian, subst_matSub, subst_pull,
  PTm.subst_num, PTm.subst_mul, pw, subst_ap2]
ipra_subst henselSeedC [subst_naturalPoint, pw, subst_ap2]
ipra_subst henselLiftOfApprox [subst_henselF, subst_henselSeedE, subst_henselSeedC]

private theorem qadd_qsub_canonical {g x : PTm n} (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] x ≐ qadd g (qsub x g) := by
  ipra_gauss_eq with [hx]

private theorem pull_canonical (G' F N : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (pull G' F N) N N :=
  rightMap_canonical (adjoint F N N) (rightMap G' F N N N) N N N

private theorem matAdd_matSub_pull_same (G' G F N : PTm n) :
    Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matSub (pull G' F N) G N N) N N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_pull, subst_matAdd, subst_matSub]
  have hc := canonical_at (pull_canonical (Syn.shift (Syn.shift G'))
    (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift N))) hi hj
  exact (qadd_qsub_canonical hc).eqTrans
    ((qadd_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans
      (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)

private theorem matIntegral_matScale_inv {p A m D N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] le one A) (hndA : Γ ⊢[PRAAx] neg (dvd p A))
    (hD : Γ ⊢[PRAAx] matDivisible p m D N N) :
    Γ ⊢[PRAAx] matIntegral p (matScale (ofGaussian oneCode (A * pw p m)) D N N) N N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hA, hndA, hD]
    using [subst_prime, subst_le, subst_neg, subst_ap2, PTm.subst_mul, subst_matScale,
      subst_ofGaussian, subst_matDivisible]
  exact qIntegral_congr _ (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (qIntegral_mul_inv_scaled hp hA hndA (matDivisible_at hD hi hj))

theorem coded_hensel_of_scaled_inverse {p d m G' A G F N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hdPos : Γ ⊢[PRAAx] le one d)
    (hdCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * d)))
    (hG' : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hG : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N)
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hInit : Γ ⊢[PRAAx] matDivisible p m (matSub (pull G' F N) G N N) N N)
    (k : PTm n) :
    let Fk := henselLiftOfApprox p d m A G' G F N k
    let Fk1 := henselLiftOfApprox p d m A G' G F N (succ k)
    Γ ⊢[PRAAx]
      matDivisible p (m * pw two k) (matSub (pull G' Fk N) G N N) N N ⋏
      (matDivisible p (m * pw two k) (matSub Fk1 Fk N N) N N ⋏
       (matIntegral p Fk N N ⋏
        matDivisible p m (matSub Fk F N N) N N)) := by
  let δ := naturalPoint d
  let c := henselSeedC p m
  let D := matSub (pull G' F N) G N N
  let E := henselSeedE p d m G' G F N
  have h4dPos : Γ ⊢[PRAAx] le one (num 4 * d) := Common.one_le_mul _ _ (by ipra_le!) hdPos
  have hPowPos : Γ ⊢[PRAAx] le one (pw p m) :=
    pw_one_le (le_trans (le_succ_self one) hp.andE₁) m
  have hDenPos : Γ ⊢[PRAAx] le one (num 4 * d * pw p m) :=
    Common.one_le_mul _ _ h4dPos hPowPos
  have hδ : Γ ⊢[PRAAx] point δ ≐ δ := point_naturalPoint d
  have hδint : Γ ⊢[PRAAx] qIntegral p δ :=
    qIntegral_of_isIntCell hp (SpreadCodedKroneckerDeterminant.isIntCell_natural d)
  have hc : Γ ⊢[PRAAx] point c ≐ c := point_naturalPoint (pw p m)
  have hcdiv : Γ ⊢[PRAAx] qDivisible p m c := qDivisible_naturalPoint_pow hp m
  have hAG := rightMap_commute_of_self_adjoint hG hA hδ hGA
  have hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N :=
    self_adjoint_scale (point_ofGaussian_oneCode hDenPos)
      (self_adjoint_sub (self_adjoint_pull F hG') hG)
  have hEint : Γ ⊢[PRAAx] matIntegral p E N N :=
    matIntegral_matScale_inv hp h4dPos hdCop hInit
  have hMul4d : Γ ⊢[PRAAx] qmul (naturalPoint (num 4)) δ ≐ naturalPoint (num 4 * d) :=
    natural_point_mul (num 4) d
  have hMulAll : Γ ⊢[PRAAx] qmul (naturalPoint (num 4 * d)) c ≐ naturalPoint (num 4 * d * pw p m) :=
    natural_point_mul (num 4 * d) (pw p m)
  have hCoeff : Γ ⊢[PRAAx] qmul (qmul qfour δ) c ≐ naturalPoint (num 4 * d * pw p m) :=
    (qmul_congr ((qmul_congr qfour_eq_naturalPoint_four (.eqRefl δ)).eqTrans hMul4d) (.eqRefl c)).eqTrans
      hMulAll
  have hInvProd : Γ ⊢[PRAAx] qmul (qmul (qmul qfour δ) c) (ofGaussian oneCode (num 4 * d * pw p m)) ≐ qone :=
    (qmul_congr hCoeff (.eqRefl (ofGaussian oneCode (num 4 * d * pw p m)))).eqTrans
      (qmul_naturalPoint_ofGaussian_oneCode hDenPos)
  have hScaleCancel : Γ ⊢[PRAAx] same (matScale (qmul (qmul qfour δ) c) E N N) D N N :=
    chain (matScale_mul (qmul (qmul qfour δ) c) (ofGaussian oneCode (num 4 * d * pw p m)) D N N)
      (chain (matScale_congr hInvProd (same_refl D N N))
        (SpreadCodedMatrixAlgebra.matScale_one D N N (matSub_canonical _ _ _ _)))
  have hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N :=
    chain (matAdd_matSub_pull_same G' G F N)
      (matAdd_congr (same_refl G N N) (flip hScaleCancel))
  have hLift := coded_hensel_padic_lift hp hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k
  have hInitCong := coded_hensel_congruent_init hp hFcan hAint hEint hFint hδint hcdiv hE hA hδ hc hAG hGA hF k
  exact .andI hLift.andE₁ (.andI hLift.andE₂.andE₁ (.andI hLift.andE₂.andE₂.andE₁ hInitCong))

theorem le_pw_two (r : PTm n) : Γ ⊢[PRAAx] le r (pw two r) := by
  ipra_induct r using [pw, subst_ap2]
  · exact zero_le _
  · ipra_step [ih] using [pw, subst_ap2]
    have hMul := Common.add_le_add ih (pw_one_le Common.one_le_two (var 0))
    have h2 : (le (var 0) (pw two (var 0)) :: Γ.map Fm.shift) ⊢[PRAAx]
        pw two (succ (var 0)) ≐ pw two (var 0) + pw two (var 0) :=
      (pw_succ two (var 0)).eqTrans (by simp only [two]; ipra_ring)
    exact le_congr (succ_eq_add_one (var 0)).eqSymm h2.eqSymm hMul

theorem coded_hensel_of_scaled_inverse_at_precision {p d m G' A G F N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hdPos : Γ ⊢[PRAAx] le one d) (hdCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * d)))
    (hG' : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hG : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hAint : Γ ⊢[PRAAx] matIntegral p A N N)
    (hFcan : Γ ⊢[PRAAx] canonicalCells F N N)
    (hFint : Γ ⊢[PRAAx] matIntegral p F N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hInit : Γ ⊢[PRAAx] matDivisible p m (matSub (pull G' F N) G N N) N N)
    (r : PTm n) :
    let Fr := henselLiftOfApprox p d m A G' G F N r
    Γ ⊢[PRAAx]
      matDivisible p r (matSub (pull G' Fr N) G N N) N N ⋏
      (matIntegral p Fr N N ⋏ matDivisible p m (matSub Fr F N N) N N) := by
  have hLift := coded_hensel_of_scaled_inverse hp hdPos hdCop hG' hG hA hAint hFcan hFint hGA hInit r
  have hLe : Γ ⊢[PRAAx] le r (m * pw two r) :=
    le_trans (le_pw_two r)
      (le_congr (one_mul (pw two r)) (.eqRefl (m * pw two r)) (Common.mul_le_mul hm (le_refl (pw two r))))
  exact .andI (matDivisible_mono hp hLe hLift.andE₁)
    (.andI hLift.andE₂.andE₂.andE₁ hLift.andE₂.andE₂.andE₂)

/-! ## Section 4: Conductor & Room-Guarded Tower Hensel Lifts -/

private theorem prime_not_dvd_mul {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] neg (rem a p ≐ zero)) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (a * b) p ≐ zero) := by
  have h2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hq := prime_eq_succ_pred hp
  refine .impI ?_
  have hc := DiophantineNumberTheory.Coprime.coprime_mul hq (gcd_prime hp ha) (gcd_prime hp hb)
  have pe : (rem (a * b) p ≐ zero) :: Γ ⊢[PRAAx] p ≐ one :=
    DiophantineNumberTheory.Coprime.eq_one_of_coprime_dvd hq.wk hc.wk Prf.hyp0
  exact lt_irrefl one _ (le_congr (.eqRefl two) pe h2.wk)

private theorem not_dvd_of_lt {c p : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hlt : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] neg (rem c p ≐ zero) := by
  refine .impI ?_
  have hpPos := Common.pos_of_one_le (le_trans hc (le_of_lt hlt))
  have hRem := (Division.div_mod_of_lt hpPos hlt).andE₂
  have hc0 : (rem c p ≐ zero) :: Γ ⊢[PRAAx] c ≐ zero := hRem.wk.eqSymm.eqTrans Prf.hyp0
  exact lt_irrefl zero _ (le_congr (.eqRefl (succ zero)) hc0 hc.wk)

private theorem one_le_pw {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) (e : PTm n) :
    Γ ⊢[PRAAx] le one (pw a e) :=
  pw_one_le ha e

theorem general_conductor_hensel_lift (P E : PTm 2) (L x p m G' F k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * (num 9239 * iterModulus P E L x))))
    (hG' : Γ ⊢[PRAAx] same (adjoint G' (two * iterWidth P E L x) (two * iterWidth P E L x))
      G' (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hFint : Γ ⊢[PRAAx] matIntegral p F (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hInit : Γ ⊢[PRAAx] matDivisible p m
      (matSub (pull G' F (two * iterWidth P E L x)) (generalLattice P E L x)
        (two * iterWidth P E L x) (two * iterWidth P E L x))
      (two * iterWidth P E L x) (two * iterWidth P E L x)) :
    let K := generalLattice P E L x
    let A := generalLatticeInv P E L x
    let N := two * iterWidth P E L x
    let d := num 9239 * iterModulus P E L x
    let Fk := henselLiftOfApprox p d m A G' K F N k
    let Fk1 := henselLiftOfApprox p d m A G' K F N (succ k)
    Γ ⊢[PRAAx]
      matDivisible p (m * pw two k) (matSub (pull G' Fk N) K N N) N N ⋏
      (matDivisible p (m * pw two k) (matSub Fk1 Fk N N) N N ⋏
       (matIntegral p Fk N N ⋏
        matDivisible p m (matSub Fk F N N) N N)) := by
  have hPair := general_lattice_inverse_pair P E L x hBases
  have hdPos := hPair.andE₁
  have hIntA := matIntegral_of_integerCells hp hPair.andE₂.andE₂.andE₁
  have hSAK := hPair.andE₂.andE₂.andE₂.andE₁
  have hSAA := hPair.andE₂.andE₂.andE₂.andE₂.andE₁
  have hKA := hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact coded_hensel_of_scaled_inverse hp hdPos hCop hG' hSAK hSAA hIntA hFcan hFint hKA hInit k

theorem ordinary_conductor_hensel_lift (α β : PTm 1) (x p m G' F k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * (num 9239 * conductor (inst1 α x) (inst1 β x)))))
    (hG' : Γ ⊢[PRAAx]
      same (adjoint G' (two * phi (conductor (inst1 α x) (inst1 β x)))
        (two * phi (conductor (inst1 α x) (inst1 β x))))
        G' (two * phi (conductor (inst1 α x) (inst1 β x)))
        (two * phi (conductor (inst1 α x) (inst1 β x))))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F (two * phi (conductor (inst1 α x) (inst1 β x)))
      (two * phi (conductor (inst1 α x) (inst1 β x))))
    (hFint : Γ ⊢[PRAAx] matIntegral p F (two * phi (conductor (inst1 α x) (inst1 β x)))
      (two * phi (conductor (inst1 α x) (inst1 β x))))
    (hInit : Γ ⊢[PRAAx] matDivisible p m
      (matSub (pull G' F (two * phi (conductor (inst1 α x) (inst1 β x))))
        (ordinaryLattice α β x)
        (two * phi (conductor (inst1 α x) (inst1 β x)))
        (two * phi (conductor (inst1 α x) (inst1 β x))))
      (two * phi (conductor (inst1 α x) (inst1 β x)))
      (two * phi (conductor (inst1 α x) (inst1 β x)))) :
    let K := ordinaryLattice α β x
    let A := ordinaryLatticeInv α β x
    let N := two * phi (conductor (inst1 α x) (inst1 β x))
    let d := num 9239 * conductor (inst1 α x) (inst1 β x)
    let Fk := henselLiftOfApprox p d m A G' K F N k
    let Fk1 := henselLiftOfApprox p d m A G' K F N (succ k)
    Γ ⊢[PRAAx]
      matDivisible p (m * pw two k) (matSub (pull G' Fk N) K N N) N N ⋏
      (matDivisible p (m * pw two k) (matSub Fk1 Fk N N) N N ⋏
       (matIntegral p Fk N N ⋏
        matDivisible p m (matSub Fk F N N) N N)) := by
  let w := iterWidth bases (exponents α β) (num 5) x
  let q := iterModulus bases (exponents α β) (num 5) x
  let N0 := two * w
  let N := two * phi (conductor (inst1 α x) (inst1 β x))
  let d0 := num 9239 * q
  let d := num 9239 * conductor (inst1 α x) (inst1 β x)
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents α β) (num 5) x
    (bases_guard (Γ := Γ) (num 5) x)
  have hN : Γ ⊢[PRAAx] N0 ≐ N := congrMul (.eqRefl two) (degree_totient α β x)
  have hd : Γ ⊢[PRAAx] d0 ≐ d := congrMul (.eqRefl (num 9239)) (power_product α β x)
  have hNatD : Γ ⊢[PRAAx] naturalPoint d0 ≐ naturalPoint d := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hd] using [subst_naturalPoint]
  have hdPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) hd hPair.andE₁
  have hIntA0 := matIntegral_of_integerCells hp hPair.andE₂.andE₂.andE₁
  have hIntA := matIntegral_congr_dim hN hN hIntA0
  have hSAK := self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₁
  have hSAA := self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₂.andE₁
  have hKA := rightMap_scale_id_congr hNatD hN hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact coded_hensel_of_scaled_inverse hp hdPos hCop hG' hSAK hSAA hIntA hFcan hFint hKA hInit k

private theorem tower_params_floor (s e p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    Γ ⊢[PRAAx]
      (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q) ⋏
      ((phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐ phi q) ⋏
       neg (dvd p (num 4 * (num 9239 * conductor (inst1 towerAlpha x0) (inst1 towerBeta x0))))) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let x0 := pairT s e
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha x0 ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta x0 ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta]
      using [SpreadNeighborOrdinaryConductor.subst_conductor]
  have hPhi : Γ ⊢[PRAAx] phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐ phi q := by
    ipra_congr (phi (var 0) : PTm 1) with [hCond] using [phi]
  have he1 : Γ ⊢[PRAAx] le one (pw (num 3) e) := one_le_pw (by ipra_le!) e
  have hs1 : Γ ⊢[PRAAx] le one (pw two s) := one_le_pw (by ipra_le!) s
  have hProdPos : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e * pw two s) := by
    have ha : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e) :=
      le_congr (Common.mul_one_right (num 3)) (.eqRefl _) (mul_le_mul_left (num 3) he1)
    have hb : Γ ⊢[PRAAx] le (num 3 * pw (num 3) e) (num 3 * pw (num 3) e * pw two s) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hs1)
    exact le_trans ha hb
  have hPhiLow : Γ ⊢[PRAAx] le (num 11520) (phi q) := by
    have hMul : Γ ⊢[PRAAx] le (num 3840 * num 3) (num 3840 * (num 3 * pw (num 3) e * pw two s)) :=
      mul_le_mul_left (num 3840) hProdPos
    refine le_congr (by ipra_ring : Γ ⊢[PRAAx] num 11520 ≐ num 3840 * num 3).eqSymm
      (tower_totient s e).eqSymm hMul
  have hPFloor : Γ ⊢[PRAAx] le (num 46081) p := by
    have hStep1 : Γ ⊢[PRAAx] le (succ (num 4 * num 11520)) (succ (num 4 * phi q)) :=
      Order.succ_le_succ (mul_le_mul_left (num 4) hPhiLow)
    exact le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 46081 ≐ succ (num 4 * num 11520)).eqSymm
      (.eqRefl _) hStep1) hRoom
  have h4 : Γ ⊢[PRAAx] neg (rem (num 4) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h9239 : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h18480 : Γ ⊢[PRAAx] neg (rem (num 18480) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h3 : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (by ipra_le! : Γ ⊢[PRAAx] lt two (num 46081)) hPFloor)
  have hPow3 := SpreadNeighborDeterminantDivisor.prime_to_power hp h3 e
  have hPow2 := SpreadNeighborDeterminantDivisor.prime_to_power hp h2 s
  have hQNz := prime_not_dvd_mul hp h18480 (prime_not_dvd_mul hp (prime_not_dvd_mul hp h3 hPow3) hPow2)
  have h4dNz := prime_not_dvd_mul hp h4 (prime_not_dvd_mul hp h9239 hQNz)
  have h4dEq : Γ ⊢[PRAAx] num 4 * (num 9239 * conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐
      num 4 * (num 9239 * q) :=
    congrMul (.eqRefl (num 4)) (congrMul (.eqRefl (num 9239)) hCond)
  have hCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * (num 9239 * conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)))) :=
    .impI (.impE h4dNz.wk ((congrAp2 remF h4dEq.wk (.eqRefl p)).eqSymm.eqTrans Prf.hyp0))
  exact .andI hCond (.andI hPhi hCop)

theorem tower_conductor_hensel_lift_of_room (s e p m G' F k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hG' : Γ ⊢[PRAAx]
      same (adjoint G' (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        G' (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFint : Γ ⊢[PRAAx] matIntegral p F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hInit : Γ ⊢[PRAAx] matDivisible p m
      (matSub (pull G' F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let Fk := henselLiftOfApprox p d m A G' K F N k
    let Fk1 := henselLiftOfApprox p d m A G' K F N (succ k)
    Γ ⊢[PRAAx]
      matDivisible p (m * pw two k) (matSub (pull G' Fk N) K N N) N N ⋏
      (matDivisible p (m * pw two k) (matSub Fk1 Fk N N) N N ⋏
       (matIntegral p Fk N N ⋏
        matDivisible p m (matSub Fk F N N) N N)) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let x0 := pairT s e
  let K := towerLattice s e
  let A := towerLatticeInv s e
  let N := two * phi q
  let d := num 9239 * q
  have hParams := tower_params_floor s e p hp hRoom
  have hCond := hParams.andE₁
  have hPhi := hParams.andE₂.andE₁
  have hCop0 := hParams.andE₂.andE₂
  have hd : Γ ⊢[PRAAx] num 9239 * conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ d :=
    congrMul (.eqRefl (num 9239)) hCond
  have hCop : Γ ⊢[PRAAx] neg (dvd p (num 4 * d)) :=
    .impI (.impE hCop0.wk
      ((congrAp2 remF (congrMul (.eqRefl (num 4)) hd.wk).eqSymm (.eqRefl p)).eqSymm.eqTrans Prf.hyp0))
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hN : Γ ⊢[PRAAx] two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ N :=
    congrMul (.eqRefl two) ((degree_totient towerAlpha towerBeta x0).eqTrans hPhi)
  have hdFull : Γ ⊢[PRAAx] num 9239 * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ d :=
    congrMul (.eqRefl (num 9239)) ((power_product towerAlpha towerBeta x0).eqTrans hCond)
  have hNatD : Γ ⊢[PRAAx] naturalPoint (num 9239 * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0) ≐
      naturalPoint d := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hdFull] using [subst_naturalPoint]
  have hdPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) hdFull hPair.andE₁
  have hIntA0 := matIntegral_of_integerCells hp hPair.andE₂.andE₂.andE₁
  have hIntA := matIntegral_congr_dim hN hN hIntA0
  have hSAK := self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₁
  have hSAA := self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₂.andE₁
  have hKA := rightMap_scale_id_congr hNatD hN hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact coded_hensel_of_scaled_inverse hp hdPos hCop hG' hSAK hSAA hIntA hFcan hFint hKA hInit k

theorem tower_conductor_hensel_at_precision_of_room (s e p m G' F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hG' : Γ ⊢[PRAAx]
      same (adjoint G' (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        G' (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFcan : Γ ⊢[PRAAx] canonicalCells F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFint : Γ ⊢[PRAAx] matIntegral p F
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hInit : Γ ⊢[PRAAx] matDivisible p m
      (matSub (pull G' F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let Fr := henselLiftOfApprox p d m A G' K F N r
    Γ ⊢[PRAAx]
      matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      (matIntegral p Fr N N ⋏ matDivisible p m (matSub Fr F N N) N N) := by
  have hLift := tower_conductor_hensel_lift_of_room s e p m G' F r hp hRoom hG' hFcan hFint hInit
  have hLe : Γ ⊢[PRAAx] le r (m * pw two r) :=
    le_trans (le_pw_two r)
      (le_congr (one_mul (pw two r)) (.eqRefl (m * pw two r)) (Common.mul_le_mul hm (le_refl (pw two r))))
  exact .andI (matDivisible_mono hp hLe hLift.andE₁)
    (.andI hLift.andE₂.andE₂.andE₁ hLift.andE₂.andE₂.andE₂)

#print axioms general_lattice_inverse_pair
#print axioms qIntegral_mul_inv_scaled
#print axioms coded_hensel_of_scaled_inverse
#print axioms coded_hensel_of_scaled_inverse_at_precision
#print axioms general_conductor_hensel_lift
#print axioms ordinary_conductor_hensel_lift
#print axioms tower_conductor_hensel_lift_of_room
#print axioms tower_conductor_hensel_at_precision_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerHenselSeed
