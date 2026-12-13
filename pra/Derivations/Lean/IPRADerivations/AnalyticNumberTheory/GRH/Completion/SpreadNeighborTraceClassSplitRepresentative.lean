import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitFamily

/-! Enlarge the chart for an ordinary representative at a new split prime using only the preceding chart at that same prime. No compatibility with the prime used in clearing the stored family is required. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open SourceCoefficientReductionSignedScalar (signed signed_zero subst_signed)
open SpreadNeighborAssembledForm (append subst_append)
open SpreadNeighborDiscriminantMatrix (scale scales scale_at subst_scale)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (cell_recovered subst_reciprocal)
open SpreadNeighborTraceProducts (basis_pair)
variable {D T L K N c : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (kron subst_kron)
variable (Y : Family) (Q : PTm 1)

theorem representative (P Q' : PTm 1) (x t : PTm n)
    (q' : Γ ⊢[PRAAx] inst1 Q' y ≐ inst1 Q x)
    (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r)
    (u : Γ ⊢[PRAAx] inst1 M y ≐ inst1 Y.size (pairT (succ r) x))
    (degree : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 P y))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (ap : Γ ⊢[PRAAx] rem (inst1 P y) (progression (inst1 Q x)) ≐ one)
    (h : Γ ⊢[PRAAx] agrees B (inst2 Y.ordinary zero (pairT t (pairT (succ r) x)))
      (inst1 Y.size (pairT (succ r) x)) (inst1 P y*inst1 P y) r (inst1 Y.places x) y) :
    let w := pairT (succ (succ r)) x
    let D := inst1 P y*inst1 P y
    let Z := adjoin R M B (basis P Q')
    Γ ⊢[PRAAx] shape Z (inst1 Y.size w) D y ⋏ agrees Z
      (inst2 (conductorLattice Y Q).forms zero (pairT one (pairT t w))) (inst1 Y.size w)
      D (succ r) (inst1 Y.places x) y := by
  dsimp only
  have size := read_size Y Q x (succ r) degree
  ipra_rw [← q'] at size using [subst_width]
  ipra_rw [degree,← q'] at h using [subst_agrees,phi]
  ipra_rw [← q'] at ap using [subst_progression]
  ipra_rw [read_family Y Q x (succ r) t degree,degree,← q']
    using [subst_agrees,subst_enlarged,subst_reference,phi]
  exact adjoin_chart R M B P Q' e u (Y.price_positive _) size hp (le_congr (.eqRefl _) q'.eqSymm hq) ap h

#print axioms representative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
