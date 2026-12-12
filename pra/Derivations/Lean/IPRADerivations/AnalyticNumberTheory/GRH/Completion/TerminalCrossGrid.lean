import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGram
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Generate the two completion tables at the solver's own samples.
The crossed Gram cells agree with the rational polynomial observations
with zero error. There is no additional clock or comparison hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode subst_entry subst_sequence)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (evaluatedTable subst_evaluatedTable)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable subst_embeddedTable)
open TerminalCrossEntries (entries)
open TerminalCrossGram (gram subst_gram)
open TerminalCrossStack (block subst_block)
open TerminalRowMinorGram (crossGram)
open TerminalSourceShortNorm (stackedRows subst_stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (P Q d h k z : PTm n) :=
  pairT TerminalCrossStack.identity (pairT (block true P d h k z) (block false Q d h k z))

def body : PTm 2 :=
  let x := var 1
  let v := fstT x
  let a := fstT v
  let b := sndT v
  row (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT x)) (entry (sndT (sndT x)) (var 0))

def table (P Q d h k X m : PTm n) :=
  sequence body m (pairT (pairT (pairT P Q) (pairT d h)) (pairT k X))

ipra_subst row [TerminalCrossStack.subst_identity,subst_block]
ipra_subst table [subst_sequence]

theorem read (P Q d h k X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (table P Q d h k X m) i ≐ row P Q d h k (entry X i) := by
  let a := pairT (pairT P Q) (pairT d h)
  have left := fst_pair (Γ := Γ) a (pairT k X)
  have right := snd_pair (Γ := Γ) a (pairT k X)
  refine (sequence_decode (x := pairT a (pairT k X)) body hi).eqTrans ?_
  ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4) (entry (var 5) (var 6)) : PTm 7)
    with [left.fstE.fstE,left.fstE.sndE,left.sndE.fstE,left.sndE.sndE,
      right.fstE,right.sndE,.eqRefl i] using [body,inst2,subst_row,subst_entry]

def product (F A B h k : PTm n) :=
  crossGram (one : PTm 2) (stackedRows F A h one one k) (stackedRows F B h one one k) (one*h) k zero

ipra_subst product [crossGram,GaussianScalarRectangularDeterminant.subst_rectangularProduct,
  TerminalRowWeightedGram.subst_weightedAdjoint,subst_stackedRows]

theorem exact_matrix (P Q d h k X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] TerminalCrossEntries.gram (table P Q d h k X m) h one one k i ≐
      product TerminalCrossStack.identity (block true P d h k (entry X i)) (block false Q d h k (entry X i)) h k := by
  have packed := read P Q d h k X m i hi
  unfold row at packed
  let u := entry (table P Q d h k X m) i
  change Γ ⊢[PRAAx] product (fstT u) (fstT (sndT u)) (sndT (sndT u)) h k ≐ _
  ipra_congr (product (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [packed.fstE,packed.sndE.fstE,packed.sndE.sndE,.eqRefl h,.eqRefl k] using [subst_product]

theorem exact_distances (P Q d h k z A t : PTm n)
    (ha : Γ ⊢[PRAAx] A ≐ product TerminalCrossStack.identity
      (block true P d h k z) (block false Q d h k z) h k) :
    Γ ⊢[PRAAx] entryDistances (evaluatedTable (embeddedTable (gram P Q d h k) k (d+d)) k z)
      A k zero (unit t) := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [ha] using [subst_product,subst_block,TerminalCrossStack.subst_identity,
    subst_gram,subst_embeddedTable,subst_evaluatedTable,subst_unit]
  ipra_scope [i,j] sh Δ shifting [P,Q,d,h,k,z,t]
  have eq := (TerminalCrossGram.entry P' Q' d' h' k' i j z' hi hj).eqTrans
    (cell_congr ha.eqSymm (.eqRefl _) (.eqRefl _))
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ (unit_positive t'))

theorem comparisons (P Q d h k X m t : PTm n) :
    Γ ⊢[PRAAx] entries (table P Q d h k X m) h one one k m
      (embeddedTable (gram P Q d h k) k (d+d)) X zero t := by
  unfold entries
  ipra_enter [hi] using [subst_table,subst_gram,subst_embeddedTable]
  ipra_scope i sh Δ shifting [P,Q,d,h,k,X,m,t]
  exact exact_distances _ _ _ _ _ _ _ _ (exact_matrix P' Q' d' h' k' X' m' i hi)

#print axioms comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGrid
