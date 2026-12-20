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
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (same flip subst_same)
open GaussianRationalHorner (subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model supported subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedAdaptedNeighbor (adaptedSplitForm_eq_pull)
open SpreadCodedTraceFamily (omegaBlock omegaMat omegaMat_integer)
open SpreadCodedAdaptedNeighbor (adaptedTracePartner)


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
  exact GaussianIntegerCells.integerCells_congr_same u h

#print axioms partner_tensor
#print axioms partner_support
#print axioms partner_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
