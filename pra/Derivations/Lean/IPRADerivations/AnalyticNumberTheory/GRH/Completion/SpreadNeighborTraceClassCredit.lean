import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassCount

/-! Keep the original automorphism weights and the compact
class list. Monotonicity at each representative therefore
gives the weighted density for the stored norm atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadMassOrbit (mass)
open SpreadNeighborShellSampling (density credit credit_at)

def alignedClasses (A : Program) (Z : Family) (B : Structure) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.compact.counts (Syn.shift y)) ⟶
    aligned A Z B (var 0) (Syn.shift y))

ipra_subst alignedClasses [Syn.shift_subst,Syn.subst_shift,subst_aligned,subst_inst1]

theorem stored_credit (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (y : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] alignedClasses A Z B y) :
    let W := A.compact.weights
    let N := inst1 A.compact.counts y
    Γ ⊢[PRAAx] le (mass (credit W (count A Z B radius)) N y)
      (mass (credit W (A.storedCount radius)) N y) := by
  dsimp only [mass]
  apply sum_le_params
  ipra_enter [ht] with [hd] using [subst_inst1]
  rw [credit_at,credit_at]
  exact mul_le_mul_left _ (stored_count A Z B radius hf hv hs _ _ hd (h.allOpen.wk.impE ht))

theorem stored_density (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (p i f x D a : PTm n)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (h : Γ ⊢[PRAAx] alignedClasses A Z B (pairT (succ i) x))
    (v : Γ ⊢[PRAAx] density A.compact (count A Z B radius) p i f x D a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) p i f x D a := by
  have hd := A.positive_size Z hs i x pos
  have u := stored_credit A Z B radius hf hv hs _ hd h
  exact le_trans v (mul_le_mul_right _ (pw_le_pw (num 4) (mul_le_mul_right _
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left two u))))))

#print axioms stored_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
