import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodic

/-! Pull an arbitrary rectangular frame back along the paired
residue map i ↦ (i mod m, i mod p). This step needs neither
coprimality nor an inverse CRT map. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborKronecker (kron subst_kron inner term data subst_data)
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalFiniteSum (sum_congr_bounded)

def address (m p i : PTm n) := p*rem i m + rem i p

def pickBody : PTm 3 :=
  cell (fstT (var 2)) (var 0)
    (address (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 1))

def pick (X a m p b : PTm n) := table pickBody a b (pairT X (pairT m p))

ipra_subst address
ipra_subst pick [subst_table]

theorem address_lt (i : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (address m p i) (p*m) :=
  offset_lt (inner i hp) (inner i hm)

theorem address_at (m i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] quo (address m p i) p ≐ rem i m ⋏ rem (address m p i) p ≐ rem i p :=
  div_mod_unique_at (q := rem i m) (Common.pos_of_one_le hp) (.eqRefl _) (inner i hp)

theorem pick_at (X m p : PTm n) (hk : Γ ⊢[PRAAx] lt k a) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] cell (pick X a m p b) k i ≐ cell X k (address m p i) := by
  refine (table_lookup pickBody _ _ _ _ _ hk hi).eqTrans ?_
  ipra_eval [pickBody,subst_cell,subst_address]

theorem pick_gram (X a : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] cell (gram (pick X a m p b) a b) i j ≐
      cell (gram X a (p*m)) (address m p i) (address m p j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ (address_lt i hm hp) (address_lt j hm hp)).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi,hj,hm,hp] using [subst_pick,subst_address,subst_adjoint,
    GaussianRationalMatrixFiniteSums.subst_scalarData]
  exact (term _ hk hi _).eqTrans ((qmul_congr (point_congr (pick_at _ _ _ hk hi)) (pick_at _ _ _ hk hj)).eqTrans
    (term _ hk (address_lt _ hm hp) _).eqSymm)

#print axioms address_at
#print axioms pick_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
