import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPacking

/-! A word of length φ² over five symbols suffices to recover
an integral isometry of both tower trace forms. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same canonicalCells_of_integerCells)
open GaussianMatrixTransport (clearMap subst_clearMap)
open GaussianRationalNaturalScale (natural_point_one)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip read subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedKroneckerDeterminant (integerCells subst_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice towerAlpha towerBeta)
open SpreadNeighborOrdinaryConductor (bases exponents tower_totient)
open SpreadCodedTowerHenselSeed (generalLattice subst_generalLattice)
open SpreadCodedTraceFamily (unrealify0 unrealify0_at subst_unrealify0 kron_same_of_same)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y A B i j : PTm n}

theorem half_pos (s e : PTm n) : Γ ⊢[PRAAx] le one (halfRank s e) := by
  have h : Γ ⊢[PRAAx] halfRank s e ≐ num 3840*(num 3*pw (num 3) e*pw two s) := tower_totient _ _
  exact le_congr (.eqRefl _) h.eqSymm (by ipra_pos)

theorem doubled_injective (a : Γ ⊢[PRAAx] integerCells A N)
    (b : Γ ⊢[PRAAx] integerCells B N)
    (h : Γ ⊢[PRAAx] same (doubled A N) (doubled B N) (two*N) (two*N)) :
    Γ ⊢[PRAAx] same A B N N := by
  refine chain (flip (doubled_readback a)) (chain ?_ (doubled_readback b))
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_same,subst_unrealify0]
  have u {i w : PTm (n+2)} {Δ : List (Fm PTm (n+2))} (h : Δ ⊢[PRAAx] lt i w) :
      Δ ⊢[PRAAx] lt i (two*w) :=
    lt_of_lt_of_le h (le_congr (.eqRefl w) (by ipra_ring) (le_add_right w w))
  exact (unrealify0_at _ _ _ _ hi hj).eqTrans
    ((read h (u hi) (u hj)).eqTrans (unrealify0_at _ _ _ _ hi hj).eqSymm)

theorem unit_box (s e : PTm n)
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (int : Γ ⊢[PRAAx] integerCells X (width s e)) :
    Γ ⊢[PRAAx] inside two (halfRank s e) (unrealify0 X (halfRank s e)) := by
  have h : Γ ⊢[PRAAx] same (clearMap X one (width s e)) X (width s e) (width s e) :=
    chain (matScale_congr natural_point_one (same_refl _ _ _))
      (matScale_one _ _ _ (canonicalCells_of_integerCells int))
  have y := integerCells_congr_same h int
  unfold inside insideRow
  change Γ ⊢[PRAAx] same (pull (generalLattice bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e)) X (width s e)) (generalLattice bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e)) (width s e) (width s e) at iso
  ipra_enter [hi,hj] with [iso,y,h] using [subst_same,subst_integerCells,subst_unrealify0,
    subst_magnitude,subst_clearMap,subst_pull,subst_generalLattice,subst_pairT,width,halfRank,modulus,
    phi,pw,subst_ap2]
  let t := Syn.shift (Syn.shift s)
  let f := Syn.shift (Syn.shift e)
  have b := small_box t f (le_refl one) iso y (first_lt t f hi) hj
  have r := (unrealify0_at _ _ _ _ hi hj).eqTrans
    (read h (first_lt t f hi) (first_lt t f hj)).eqSymm
  exact le_congr (magnitude_congr r).eqSymm (.eqRefl _) (Common.le_of_lt_succ
    (lt_congr (.eqRefl _) (Common.mul_one_right _) b))

def unitWord (s e X : PTm n) :=
  pack two (halfRank s e) (unrealify0 X (halfRank s e))

def candidateUnit (s e w : PTm n) :=
  doubled (grid two (halfRank s e) w) (halfRank s e)

theorem unit_recover (s e : PTm n) (int : Γ ⊢[PRAAx] integerCells X (width s e))
    (iso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (basePartner s e) X (width s e)) (basePartner s e)
      (width s e) (width s e)) :
    Γ ⊢[PRAAx] same (candidateUnit s e (unitWord s e X)) X (width s e) (width s e) := by
  have a := (residual_isometry s e int iso u).andE₁
  exact chain (kron_same_of_same (same_refl (matId two) two two) (unpack a (unit_box s e iso int)))
    (flip (doubled_tower s e int iso u))

#print axioms half_pos
#print axioms doubled_injective
#print axioms unit_box
#print axioms unit_recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
