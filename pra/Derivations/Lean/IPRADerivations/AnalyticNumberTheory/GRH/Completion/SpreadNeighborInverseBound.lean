import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCompression

/-! A bounded inverse for a product isometry.
An inverse supplied as an arbitrary code may contain irrelevant
data beyond the matrix rectangle. Replacing Y by Y(XY) produces a
product code for the same inverse. The positive trace form in the
opposite direction then bounds its full code as well. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborInverseBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadMatrixTrace (same pre post chain star flip assoc reverse_product)
open SpreadMatrixCompression (column_star)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadInducedAction (identity_of_same right_product)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral subst_integralRow)
open SpreadNeighborLattice (inverse subst_inverse isometry)
open SpreadNeighborTraceForm (pull compose restored_product)
open SpreadNeighborGramFrame (frame diagonal product)
open SpreadNeighborCodeBound (bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalize (X Y N : PTm n) := rightMap Y (rightMap X Y N N N) N N N

ipra_subst normalize [subst_rightMap]

variable {X Y N S T H U L C I : PTm n}

theorem restored (h : Γ ⊢[PRAAx] inverse X Y N) :
    Γ ⊢[PRAAx] inverse X (normalize X Y N) N := by
  let B := rightMap X Y N N N
  refine .andI (identity_of_same ?_ h.andE₁) (identity_of_same ?_ h.andE₂)
  · exact chain (assoc Y B X N N N N)
      (chain (pre Y N (assoc X Y X N N N N)) (restored_product h.andE₂ Y X))
  · exact restored_product h.andE₁ X Y

theorem fixed {q r : PTm n} (e : Γ ⊢[PRAAx] r ≐ recode q) (h : Γ ⊢[PRAAx] integer q) :
    Γ ⊢[PRAAx] integer r := by
  have v := recode_eq (Γ := Γ) (recode q) (recode_canonical q)
  ipra_rw [e] using [subst_integer]
  dsimp only [integer]
  ipra_rw* [v] using [SourceCoefficientReductionSignedScalar.subst_signed]
  exact h

theorem normalized (h : Γ ⊢[PRAAx] inverse X Y N) (g : Γ ⊢[PRAAx] integral Y N) :
    Γ ⊢[PRAAx] integral (normalize X Y N) N := by
  ipra_enter [hi] with [h,g] using [subst_inverse,subst_integral,subst_integralRow,subst_normalize]
  ipra_enter [hj] with [hi,h,g] using [subst_inverse,subst_integral,subst_integer,subst_cell,subst_normalize]
  exact fixed (left_inverse_map_at _ _ _ _ _ _ _ _ h.andE₁ hi hj)
    (SpreadNeighborResidueMatrix.entry g hi hj)

theorem normalize_isometry {Q : PTm 2} {M t u : PTm n} (h : Γ ⊢[PRAAx] isometry Q M N t u X Y) :
    Γ ⊢[PRAAx] isometry Q M N t u X (normalize X Y N) := by
  ipra_obtain ⟨a,b,c,d⟩ := h
  exact .andI a (.andI (normalized c b) (.andI (restored c) d))

theorem pull_same (X : PTm n) (h : Γ ⊢[PRAAx] same T S N N) :
    Γ ⊢[PRAAx] same (pull T X N) (pull S X N) N N :=
  pre (adjoint X N N) N (post X N h)

theorem trivial_pull (H L : PTm n) (h : Γ ⊢[PRAAx] identityCells I N) :
    Γ ⊢[PRAAx] same (pull (gram H L N) I N) (gram H L N) N N := by
  let A := adjoint I N N
  let T := gram H L N
  have r := right_product I (adjoint H L N) H N L N h
  have e := column_star (Γ := Γ) H L N
  exact chain (pre A N r) (chain (pre A N (flip e))
    (chain (flip (reverse_product T I N N N)) (chain (star r) e)))

theorem reverse (f : Γ ⊢[PRAAx] frame T H U L N C) (h : Γ ⊢[PRAAx] inverse X Y N)
    (e : Γ ⊢[PRAAx] same (pull T X N) S N N) :
    Γ ⊢[PRAAx] same (pull S Y N) T N N := by
  refine chain (pull_same Y (flip e)) (chain (flip (compose T X Y N)) ?_)
  exact chain (pull_same _ f.andE₁) (chain (trivial_pull _ _ h.andE₂) (flip f.andE₁))

theorem inverse_bound {V W : PTm n} (f : Γ ⊢[PRAAx] frame T H U L N C)
    (d : Γ ⊢[PRAAx] diagonal T N C) (g : Γ ⊢[PRAAx] frame S V W L N C)
    (h : Γ ⊢[PRAAx] inverse X Y N) (u : Γ ⊢[PRAAx] integral Y N)
    (e : Γ ⊢[PRAAx] same (pull T X N) S N N) :
    Γ ⊢[PRAAx] le (normalize X Y N) (bound N C) :=
  product _ _ g (reverse f (restored h) e) d (normalized h u)

#print axioms normalize_isometry
#print axioms inverse_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborInverseBound
