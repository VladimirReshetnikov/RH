import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianPrimeScaling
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
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qadd qmul canonical ofGaussian subst_ofGaussian)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalConjugation (point)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_one natural_point_add natural_point_mul subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDeterminant (scalarCellsEqual)
open GaussianScalarDiagonalDeterminant (diagonal)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same row flip chain)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborOrdinaryBlock (block block01 block10 subst_block)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor degree_totient power_product)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId canonicalCells matAdd_at matSub_at matScale_at matAdd_congr matScale_congr
   matSub_canonical rightMap_canonical canonical_at same_refl matScale_mul self_adjoint_sub
   self_adjoint_scale subst_matAdd subst_matSub subst_matScale)
open SpreadCodedHermitianNewton (qtwo qfour)
open SpreadCodedPAdicIntegrality
  (qDivisible qIntegral matDivisible matDivisibleRow matIntegral qIntegral_congr matDivisible_at
   matDivisible_mono subst_matDivisible)
open SpreadCodedHenselLift (henselF subst_henselF)
open SpreadCodedHenselConvergence (coded_hensel_padic_lift coded_hensel_congruent_init)
open SpreadCodedKroneckerDeterminant
  (integerCells kron kron_isKron integerCells_of_isKron matrixProduct_kron_diagonal adjBlock
   block_mul_adjBlock integerCells_block integerCells_adjBlock subst_kron subst_adjBlock)
open SpreadCodedCyclotomicGramInverse
  (primeBlock primeInv ppForm ppInv iterWidth iterModulus iterForm iterInv subst_iterWidth subst_iterForm
   subst_iterInv iter_spec ordinaryLattice towerAlpha towerBeta towerLattice tower_dimension_eq
   tower_scale_eq tower_coprime_of_room)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Representation Bridges and Dimension Congruence -/

export GaussianKroneckerOperations
  (same_of_scalarCellsEqual diagonal_same_matScale_id diagonal_canonical
   rightMap_scale_id_of_product_diagonal rightMap_commute_of_self_adjoint)

export GaussianIntegerCells (rightMap_same_matrixProduct matrixProduct_canonical)

export GaussianIntegerCells
  (qIntegral_of_isIntCell matIntegral_of_integerCells same_congr_dim self_adjoint_congr_dim
   rightMap_scale_id_congr matIntegral_congr_dim)

/-! ## Section 2: Self-Adjointness and Scaled Inverse Pairs for Conductor Lattices -/

export GaussianPrimeScaling (point_naturalPoint point_ofGaussian_oneCode)

export GaussianKroneckerOperations (point_qnegative_qone self_adjoint_diagonal self_adjoint_kron)

export SpreadCodedCyclotomicGramInverse
  (self_adjoint_idMat self_adjoint_scaleDiag self_adjoint_primeBlock self_adjoint_primeInv
   self_adjoint_ppForm self_adjoint_ppInv self_adjoint_iter)

open SpreadCodedKroneckerDeterminant (adjBlock01 adjBlock10)

theorem self_adjoint_block : Γ ⊢[PRAAx] same (adjoint block two two) block two two :=
  GaussianSmallTables.self_adjoint_of_integerCells_two integerCells_block (block01.eqTrans block10.eqSymm)

theorem self_adjoint_adjBlock : Γ ⊢[PRAAx] same (adjoint adjBlock two two) adjBlock two two :=
  GaussianSmallTables.self_adjoint_of_integerCells_two integerCells_adjBlock
    (adjBlock01.eqTrans adjBlock10.eqSymm)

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

export GaussianPrimeScaling (qIntegral_mul_inv_scaled qDivisible_naturalPoint_pow)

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

export GaussianPrimeScaling (qmul_naturalPoint_ofGaussian_oneCode)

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
  have hCop := (tower_coprime_of_room s e p hp hRoom).andE₂.andE₂
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hN := tower_dimension_eq (Γ := Γ) s e
  have hdFull := tower_scale_eq (Γ := Γ) s e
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
