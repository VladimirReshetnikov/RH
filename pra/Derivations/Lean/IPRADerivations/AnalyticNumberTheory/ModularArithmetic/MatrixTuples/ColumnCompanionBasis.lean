import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomBasisCount

/-! # Certifying a lower block by a split spanning list of intertwiners -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix fieldData scalarMatrix field_chart subst_companionMatrix subst_fieldData)
open PackedRectangle
  (splitBasis subst_splitBasis homCount homCount_of_splitBasis coordinates_of_splitBasis)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H t r b T z K w y : PTm n} {f : ZB} {U R : PTm 2}

def companionBasis (U R : PTm 2) (p d H t K T w y : PTm n) :=
  splitBasis U scalarMatrix R p d t K T (companionMatrix p d H) w (fieldData p d H) y

ipra_subst companionBasis [subst_splitBasis,subst_companionMatrix,subst_fieldData]

theorem companion_basis_count (h : Γ ⊢[PRAAx] valid p d H)
    (e : Γ ⊢[PRAAx] companionBasis U R p d H t K T w y) :
    Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) K :=
  homCount_of_splitBasis (base h) (field_chart h) e

theorem companionCase_of_basis (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le b r)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] companionBasis U R p d H (monus (d*r) (d*b)) K T w y)
    (hw : Γ ⊢[PRAAx] blockHomWeights f p (d*r) (d*b) (standard p d H r) T d (companionMatrix p d H) z) :
    Γ ⊢[PRAAx] companionCase f U R p d H r b T z :=
  companionCase_of_coordinates h hb hk e.andE₂.andE₁
    (coordinates_of_splitBasis (base h) (field_chart h) e) hw

#print axioms companion_basis_count
#print axioms companionCase_of_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
