import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianRowSelectors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUniformFibres

/-! # Paired labels for every source slot

The row component of each label is exactly the global row read
from the fibre table. The column selector still reads the initial
segment when the original diagram has initial columns. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingBlocks (groups)
open GaussianInitialMinor (initialColumns subst_initialColumns)
open GaussianInitialSelectors (prefix_columns)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open GaussianRowSelectors (pairedPrefix subst_pairedPrefix)
open private labelRow from IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianRowSelectors
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (dimension subst_dimension height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d M R k y : PTm n} {g : PTm 2}

theorem paired_prefix (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) (hk : Γ ⊢[PRAAx] lt k d) :
    let B := entry (paired g D d R y) k
    Γ ⊢[PRAAx] pairedPrefix (scalarFields (fstT B) 0) (entry (uniformFibres g d R y) k) (dimension B) := by
  dsimp only
  ipra_rw [paired_dimension (D := D) g R y hk] using [subst_pairedPrefix]
  have m := uniform_dimension c a hk
  unfold pairedPrefix labelRow
  ipra_enter [hi,hj] with [m,hk] using [subst_entry,subst_dimension,subst_paired,subst_uniformFibres,
    subst_scalarFields,subst_cell]
  ipra_scope [i,j] sh Δ shifting [R,y]
  refine (paired_at g R' y' hk hi hj).eqTrans ?_
  ipra_rw [uniform_fibre_at g y' hk (lt_congr (.eqRefl _) m hi)]

theorem paired_initial (g : PTm 2) (R y : PTm n) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let B := entry (paired g D d R y) k
    Γ ⊢[PRAAx] initialColumns (scalarFields (fstT B) 3) (height B) := by
  have e : Γ ⊢[PRAAx] scalarFields (fstT (entry (paired g D d R y) k)) 3 ≐
      GaussianInitialSelectors.initialRows (height (entry D k)) := ipra_chain [← columns_at (paired g D d R y) d k hk,
    entry_congr ((paired_columns g D d R y).eqTrans init) (.eqRefl k),initialFilling_at D hk]
  dsimp only
  ipra_rw [e,paired_height (D := D) g R y hk] using [subst_initialColumns]
  exact prefix_columns _

#print axioms paired_prefix
#print axioms paired_initial

end LeanProofs.IPRA.Analysis.GaussianFillingAction
