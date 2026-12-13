import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithHalf

/-! The second trace form KΩ is supported by the same split chart as K.
In particular its pullback by the rational change of coordinates is
globally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported fixed)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor tower_determinant hensel_of_model)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells henselLiftOfApprox towerLatticeInv)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open SpreadCodedAdaptedNeighbor (adaptedSplitForm adaptedSplitInv adaptedSplitForm_eq_pull
  adapted_split_neighbor_gram_inv adapted_split_neighbor_det_nonzero)
open SpreadCodedShellBounds (tower_lattice_inverse_pair_exact)
open SpreadCodedTraceFamily (omegaBlock omegaMat omegaBlock_add_bar block_omega_adjoint
  integerCells_omegaBlock omegaMat_integer)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborPullAdjoint (pull_adjoint)
open SpreadMatrixTrace (reverse_product)
open SpreadCodedTowerHenselSeed (self_adjoint_block)
open SpreadCodedAdaptedNeighbor (isIntCell_point adaptedTracePartner)

open SpreadNeighborTraceForm (compose)
open SpreadNeighborSplitWeak (scaled)

def basePartner (s e : PTm n) := rightMap (towerLattice s e) (omegaMat (halfRank s e))
  (width s e) (width s e) (width s e)

def partner (s e p k : PTm n) :=
  adaptedTracePartner (towerLattice s e) (towerChart s e p k) p k (halfRank s e)

theorem partner_tensor (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] isKron (basePartner s e) mixedBlock (residual s e)
      two two (halfRank s e) (halfRank s e) := by
  have b := tower_data s e hp
  have t := tensor_product b.andE₁ (kron_isKron omegaBlock (matId (halfRank s e)) two two _ _)
  exact tensor_congr t (same_refl _ _ _) (same_refl _ _ _)
    (flip (rightMap_id_right _ _ _ b.andE₂.andE₁))

theorem partner_support (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] model p one k (pull (basePartner s e) (towerChart s e p k) (width s e))
      (width s e) := by
  have v := valid_tower (Γ := Γ) s e
  unfold valid compatible at v
  ipra_rcases v as ⟨l,r,_,_,_,_,d⟩
  have b := tower_data s e hp
  let X := shear p (modulus s e)
  let W := invRoot p (modulus s e)
  have h := unimodular_columns hp (tower_room s e hp a).andE₁ a
  have z := above_disc hp (tower_room s e hp a).andE₁ a
  have f := four_integer (Γ := Γ) X (X*W+one) one W
  exact model_of_bases hp hk (partner_tensor s e hp) b.andE₂.andE₂
    (residual_pair s e).andE₂.andE₁ l r d
    (mixed_valuation hp z f lo
      (qDivisible_congr _ _ (binary_norm lo (four00 X (X*W+one) one W)
        (four10 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₁)))
    (mixed_valuation hp z f hi
      (qDivisible_congr _ _ (binary_norm hi (four01 X (X*W+one) one W)
        (four11 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₂)))

private theorem integer_copy (h : Γ ⊢[PRAAx] same A B u u)
    (b : Γ ⊢[PRAAx] integerCells B u) :
    Γ ⊢[PRAAx] integerCells A u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h,b] using [subst_same,subst_integerCells,subst_cell,subst_isIntCell]
  exact isIntCell_congr (read h hi hj).eqSymm (integerCells_at b hi hj)

theorem partner_integer (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] integerCells (partner s e p k) (width s e) := by
  have t := (integral_frame s e p hk).andE₁
  have b : Γ ⊢[PRAAx] integerCells (basePartner s e) (width s e) :=
    map_integer (tower_integer s e) (omegaMat_integer _)
  have h := scaled_integer hp (map_integer (adjoint_integer t) (map_integer b t))
    (partner_support s e hp hk a)
  have u := adaptedSplitForm_eq_pull (Γ := Γ) (basePartner s e) (towerChart s e p k) p k (width s e)
  exact integer_copy u h

#print axioms partner_tensor
#print axioms partner_support
#print axioms partner_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
