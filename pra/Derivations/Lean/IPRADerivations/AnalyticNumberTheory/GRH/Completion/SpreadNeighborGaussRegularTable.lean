import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularBasis

/-! Compute the symmetric integer matrices of the
coefficient equations, and the target p²·1. The number of
scalar coordinates and the coefficient degree are input
programs. The number of initial lattice vectors is chosen
by the same width as the primitive frequency criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

def count (f : PTm n) := two*Rank.width f

def payload (f ℓ z : PTm n) := pairT (pairT f ℓ) z

def body (A : Structure) : PTm 2 :=
  let u := sndT (var 1)
  let f := fstT (fstT u)
  entry A (count f) f (sndT (fstT u)) (fstT (var 1)) (var 0) (sndT u)

def forms (A : Structure) (D F : PTm 1) : PTm 2 :=
  let z := sndT (var 1)
  SpreadNeighborPartMatrix.table (body A) (inst1 D z) (payload (inst1 F z) (var 0) z)

def targets (P : PTm 1) : PTm 2 :=
  let p := inst1 P (var 1)
  signed (p*p*eqb (var 0) zero) zero

def data (A : Structure) (D F K P : PTm 1) : Data :=
  ⟨forms A D F,targets P,K,F,D,zero⟩

ipra_subst count [Rank.subst_width]
ipra_subst payload

theorem count_pos (f : PTm n) : Γ ⊢[PRAAx] le one (count f) := by
  unfold count Rank.width
  ipra_le!

theorem trace_at (A : Structure) (D F : PTm 1) (ℓ z : PTm n) :
    Γ ⊢[PRAAx] trace (forms A D F) ℓ z ≐ SpreadNeighborPartMatrix.table (body A) (inst1 D z) (payload (inst1 F z) ℓ z) := by
  unfold trace
  change Γ ⊢[PRAAx] Syn.subst ![ℓ,pairT zero z] (forms A D F) ≐ _
  simp only [forms,SpreadNeighborPartMatrix.subst_table,subst_payload,subst_inst1,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair] using [SpreadNeighborPartMatrix.subst_table,subst_payload]

theorem target_at (P : PTm 1) (ℓ z : PTm n) :
    inst2 (targets P) ℓ z = signed (inst1 P z*inst1 P z*eqb ℓ zero) zero := by
  change Syn.subst ![ℓ,z] (targets P) = _
  simp only [targets,subst_signed,PTm.subst_mul,subst_inst1,subst_eqb,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem cell_at (A : Structure) (D F : PTm 1) (ℓ z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 D z)) (hj : Γ ⊢[PRAAx] lt j (inst1 D z)) :
    let f := inst1 F z
    Γ ⊢[PRAAx] cell (trace (forms A D F) ℓ z) i j ≐ entry A (count f) f ℓ i j z := by
  dsimp only
  ipra_rw [trace_at A D F ℓ z] using [subst_cell]
  refine (SpreadNeighborPartMatrix.at_cell (body A) _ hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (payload (inst1 F z) ℓ z)] (body A) ≐ _
  simp only [body,payload,subst_entry,subst_count,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair,fst_pair] using [subst_entry,subst_count]

#print axioms target_at

end Regular

#print axioms Regular.cell_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
