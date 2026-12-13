import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAppended

/-! Read the literal enlarged table of the conductor lattice. Its first trace matrix is obtained by adjoining the computed reference to the previous ordinary representative, with the stored normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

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

theorem read_reference (x : PTm n) (e : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    Γ ⊢[PRAAx] inst2 (conductorLattice Y Q).reference zero x ≐ reference (inst1 Q x) := by
  refine (SpreadNeighborKronecker.leading Y (form (powerBasis Q)) x).eqTrans ?_
  ipra_rw [e] using [subst_kron]
  unfold reference
  simp only [inst1,subst_form,subst_powerBasis]
  exact .eqRefl _

theorem read_size (x i : PTm n) (e : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    Γ ⊢[PRAAx] inst1 Y.size (pairT (succ i) x) ≐
      inst1 Y.size (pairT i x) + width (inst1 Q x) :=
  (Y.size_step i x).eqTrans (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) e).eqTrans (mul_comm _ _)))

theorem read_family (x i t : PTm n) (e : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x)) :
    let v := pairT i x
    let w := pairT (succ i) x
    Γ ⊢[PRAAx] inst2 (conductorLattice Y Q).forms zero (pairT one (pairT t w)) ≐
      enlarged (inst2 Y.ordinary zero (pairT t v)) (reference (inst1 Q x)) (Y.price v)
        (inst1 Y.size v) (inst1 Y.size w) := by
  refine ((conductorLattice Y Q).split_at zero t i x).eqTrans ?_
  unfold Family.enlarged
  rw [Family.adjust_at]
  ipra_rw [snd_pair,read_reference Y Q x e] using [subst_append]

#print axioms read_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
