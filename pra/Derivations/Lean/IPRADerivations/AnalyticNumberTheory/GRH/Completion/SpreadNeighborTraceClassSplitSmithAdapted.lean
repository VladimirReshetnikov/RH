import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLiftInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedAdaptedNeighbor

/-! The ordinary Smith chart in the adapted-neighbor presentation.

The mixed blocks may be units, so the stronger splitNeighborForm
hypothesis would preclude some admissible charts. Transfer integrality
from the supported model, then use the adapted Gram and determinant
theorems with the exact inverse (c = 1). -/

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

def form (s e p k : PTm n) :=
  adaptedSplitForm (towerLattice s e) (towerChart s e p k) p k (width s e)

def dual (s e p k : PTm n) :=
  adaptedSplitInv (towerLatticeInv s e) (towerBack s e p k) p k (width s e)

theorem same_form (s e p k : PTm n) :
    Γ ⊢[PRAAx] same (form s e p k) (neighbor s e (towerChart s e p k) p k) (width s e) (width s e) :=
  adaptedSplitForm_eq_pull _ _ _ _ _

private theorem copy_integer (h : Γ ⊢[PRAAx] same A B u u)
    (b : Γ ⊢[PRAAx] integerCells B u) :
    Γ ⊢[PRAAx] integerCells A u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h,b] using [subst_same,subst_integerCells,subst_cell,subst_isIntCell]
  exact isIntCell_congr (read h hi hj).eqSymm (integerCells_at b hi hj)

theorem unit_return (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (rightMap (towerBack s e p k) (towerChart s e p k) N N N)
      (matScale (naturalPoint one) (matId N) N N) N N :=
  chain (integral_frame s e p hk).andE₂.andE₂.andE₂
    (flip (chain (matScale_congr natural_point_one (same_refl _ _ _))
      (matScale_one _ _ _ (matId_canonical _))))

theorem adapted_package (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let G := form s e p k
    let D := dual s e p k
    let N := width s e
    let d := num 9239 * modulus s e
    Γ ⊢[PRAAx] integerCells G N ⋏ same (adjoint G N N) G N N ⋏
      same (rightMap D G N N N) (matScale (naturalPoint d) (matId N) N N) N N ⋏
      neg (scalarDet G N ≐ qzero) := by
  intro G D N d
  have hu := le_trans (le_succ_self one) hp.andE₁
  have hv := unit_return s e p hk
  have h := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  ipra_rcases h as ⟨hd,_,_,symm,t,m⟩
  have inv := adapted_split_neighbor_gram_inv (k := k) hu (le_refl one) hv symm t m
  have det := adapted_split_neighbor_det_nonzero (k := k) hd hu (le_refl one) hv symm t m
  have u := copy_integer (same_form s e p k) (neighbor_integer s e hp hk a)
  have eq : Γ ⊢[PRAAx] naturalPoint (one*one*d) ≐ naturalPoint d := by
    ipra_rw [one_mul one,one_mul d] using [GaussianRationalNaturalScale.subst_naturalPoint]
  exact .andI u (.andI inv.andE₁ (.andI
    (chain inv.andE₂.andE₂ (matScale_congr eq (same_refl _ _ _))) det))

#print axioms same_form
#print axioms unit_return
#print axioms adapted_package

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
