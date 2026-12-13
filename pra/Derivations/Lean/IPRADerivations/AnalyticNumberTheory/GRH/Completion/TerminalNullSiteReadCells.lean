import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadFold

/-! Transport one complete Leibniz product using the original column order of the two determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound count subst_count)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at rawProduct
  subst_rawProduct signedBody signedTerm signed_body_at scalarDet scalar_leibniz)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (p F H z d A B m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    realizes (Syn.shift p) (Syn.shift F) (Syn.shift H) (Syn.shift z) (Syn.shift d)
      (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_realizes,subst_cell]

def cells (p F H z d A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    row (Syn.shift p) (Syn.shift F) (Syn.shift H) (Syn.shift z) (Syn.shift d)
      (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
ipra_subst cells [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem cell_at (p F H z d A B m i j : PTm n)
    (h : Γ ⊢[PRAAx] cells p F H z d A B m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] realizes p F H z d (cell A i j) (cell B i j) := by
  have r : Γ ⊢[PRAAx] row p F H z d A B m i := by
    ipra_elim h at i with [hi] using [cells,subst_row]
  ipra_elim r at j with [hj] using [row,subst_realizes,subst_cell]

theorem realize_word (p F S H z d A B m w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (m*d) F)
    (h : Γ ⊢[PRAAx] cells p F H z d A B m) :
    Γ ⊢[PRAAx] realizes p F H z (m*d) (liftedProduct factorBody p F S H m (factorData A m w))
      (rawProduct B m w) := by
  ipra_rw [← constant_bound m d] using [subst_realizes]
  refine realize_fold _ _ _ _ _ _ _ _ _ _ _ _ hp
    (lt_congr (constant_bound _ _).eqSymm (.eqRefl _) room) ?_
  ipra_enter [hi] with [h] using [subst_factorData,subst_cells]
  ipra_scope i sh Δ shifting [p,F,H,z,d,A,B,m,w]
  ipra_rw [factor_body_at A' m' w' i,factor_body_at B' m' w' i] using [subst_realizes]
  exact cell_at _ _ _ _ _ _ _ _ _ _ h (digit_bound _ _ _ hi) hi

#print axioms cell_at
#print axioms realize_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
