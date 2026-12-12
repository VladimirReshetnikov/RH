import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujanCells

/-! Use the conductor at the current payload to build the ordinary
two-block lattice. The leading reference form and its integral Gram
presentation now need no externally chosen list of primes or exponents.
Higher members of the family are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val le_val_of_dvd)
open SpreadNeighborIdeal (step subst_step)
open SourceCoefficientReductionSignedScalar (signed_congr signed_mul signed_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om sq)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {e d g : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborKronecker (leading tensor read_pair)
open SpreadNeighborOrdinaryBlock (blockValue)
open SpreadNeighborCoefficientCount (block_cell)
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same subst_same)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable (Y : Family) (Q : PTm 1) (x : PTm n)

def conductorLattice := tensor Y (form (powerBasis Q))

theorem power_readback (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    let z := powerBasis Q
    let f := inst1 Y.places x
    Γ ⊢[PRAAx] integral (inst1 (form z) x) f ⋏
      same (inst1 (form z) x) (gram (inst1 (frame z) x) (inst1 (height z) x) f) f f := by
  dsimp only
  ipra_rw [width] using [subst_integral,subst_same,subst_gram]
  simp only [inst1,subst_form,subst_frame,subst_height,subst_powerBasis]
  exact basis_metric hq

theorem lattice_metric (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    let Z := conductorLattice Y Q
    let z := powerBasis Q
    let V := SpreadNeighborKronecker.frame Y (frame z) (height z)
    let l := SpreadNeighborKronecker.height (height z)
    let B := inst2 Z.reference zero x
    let r := Z.width x
    Γ ⊢[PRAAx] integral B r ⋏ same B (gram (inst1 V x) (inst1 l x) r) r r := by
  have e := power_readback Y Q x hq width
  have h := le_congr (.eqRefl _) width.eqSymm (totient_positive _ hq)
  exact .andI (SpreadNeighborKronecker.tensor_integral Y _ x h e.andE₁)
    (SpreadNeighborKronecker.tensor_gram Y _ _ _ x h e.andE₂)

private theorem first_cell (C : PTm 1) {a b j : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hi : Γ ⊢[PRAAx] lt i (inst1 Y.places x)) (hj : Γ ⊢[PRAAx] lt j (inst1 Y.places x)) :
    let f := inst1 Y.places x
    Γ ⊢[PRAAx] cell (inst2 (tensor Y C).reference zero x) (f*a+i) (f*b+j) ≐
      qmul (signed (blockValue a b) zero) (cell (inst1 C x) i j) := by
  intro f
  have v := div_mod_unique_at (q := b) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (.eqRefl _) hj
  ipra_rw [leading Y C x] using [subst_cell]
  refine (read_pair _ _ ha hi (offset_lt hj hb)).eqTrans ?_
  ipra_rw [v.andE₁,v.andE₂] using [subst_cell,subst_qmul]
  exact qmul_congr (block_cell _ _ ha hb) (.eqRefl _)

private theorem scale_cell {a b c u v : PTm n} (h : Γ ⊢[PRAAx] a ≐ qmul b c)
    (t : Γ ⊢[PRAAx] qmul u c ≐ v) : Γ ⊢[PRAAx] qmul u a ≐ qmul b v :=
  (qmul_congr (.eqRefl u) h).eqTrans ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _)).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) t))))

theorem lattice_trace {a b j : PTm n} (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hi : Γ ⊢[PRAAx] lt i (inst1 Y.places x)) (hj : Γ ⊢[PRAAx] lt j (inst1 Y.places x)) :
    let f := inst1 Y.places x
    let c := inst1 Q x
    let d := step (monus i j + monus j i) c
    let B := inst2 (conductorLattice Y Q).reference zero x
    Γ ⊢[PRAAx] le one (phi d) ⋏
      (qmul (signed (phi d) zero) (cell B (f*a+i) (f*b+j)) ≐
        qmul (signed (blockValue a b) zero)
          (signed (phi c * muP (succ c) d) (phi c * muN (succ c) d))) := by
  intro f c d B
  have t := ramanujan_cell hq (lt_congr (.eqRefl _) width hi) (lt_congr (.eqRefl _) width hj)
  have r := first_cell Y x (form (powerBasis Q)) ha hb hi hj
  have e : inst1 (form (powerBasis Q)) x = form (powerBasis (inst1 Q x)) := by
    simp only [inst1,subst_form,subst_powerBasis]
  rw [e] at r
  exact .andI t.andE₁ (scale_cell r t.andE₂)

#print axioms lattice_metric
#print axioms lattice_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
