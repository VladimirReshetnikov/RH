import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramTransfer

/-! Check independence before applying the filling to every
class. A nonzero minor can be exhibited on the smaller matrix
of original coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianScalarDeterminant (scalarDet)
open TerminalFillingMinorAction (selectionIn)
open TerminalRowMinor (rowMinor)
open TerminalReferenceGram (rank_of_minor reference_shape)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorReference (referenceClasses)
open TerminalReferenceGram (coordinates coordinate_shape filled_rank)
open RationalRowSpanGaussianEmbedding (matrix)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r u i : PTm 1)

def originalCoordinates :=
  referenceClasses (compile a L r u).original a.degree i a.classes a.coordinates
    a.columns a.group a.support r

def coordinateMinor (P : PTm 1) :=
  let X := coordinates (originalCoordinates a L r u i) a.classes a.coordinates a.columns
  selectionIn P a.columns (a.coordinates*a.classes) ⋏
  neg (scalarDet (rowMinor X P a.columns) a.columns ≐ qzero)

def injectiveFilling :=
  rank (RationalRowSpanGaussianEmbedding.matrix a.filling a.rows a.coordinates)
    a.rows a.coordinates ≐ a.coordinates

theorem before_filling (hb : Γ ⊢[PRAAx] le one a.rows)
    (hn : Γ ⊢[PRAAx] le one a.coordinates) (f : Γ ⊢[PRAAx] injectiveFilling a) :
    Γ ⊢[PRAAx] rank (referenceAt a L r u i) (a.rows*a.classes) a.columns ≐
      rank (coordinates (originalCoordinates a L r u i) a.classes a.coordinates a.columns)
        (a.coordinates*a.classes) a.columns :=
  filled_rank a.filling (originalCoordinates a L r u i) a.classes a.rows a.coordinates
    a.columns hb hn f

theorem independent_of_coordinates (P : PTm 1) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hn : Γ ⊢[PRAAx] le one a.coordinates) (f : Γ ⊢[PRAAx] injectiveFilling a)
    (h : Γ ⊢[PRAAx] coordinateMinor a L r u i P) :
    Γ ⊢[PRAAx] independentAt a L r u i :=
  (before_filling a L r u i hb hn f).eqTrans
    (rank_of_minor _ _ _ _ (coordinate_shape _ _ _ _) h.andE₁ h.andE₂)

#print axioms before_filling
#print axioms independent_of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
