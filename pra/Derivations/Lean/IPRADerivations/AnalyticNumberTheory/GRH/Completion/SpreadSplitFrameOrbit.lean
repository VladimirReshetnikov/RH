import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFrameColumn

/-! Generate the two-sided ideal of a list of functions on
the split group. The column numbered (tG+u)G+v evaluates
the t-th seed at the product u i v of group elements. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (subst_contract subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (subst_rank)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open SpreadOrthogonalProjector (subst_projector subst_adjoint subst_dual)
open SpreadMatrixTrace (subst_same subst_row)
open SpreadProjectorSize (subst_onto)
open SpreadPivotCoordinates (subst_frame)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadSingular
  (subst_field subst_belongs survivors subst_survivors groupWord subst_groupWord subst_groupRank product
   subst_product subst_identity subst_reciprocal transportIndex subst_transportIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

def width (G m : PTm n) := m*G*G
def pack (G t u v : PTm n) := (t*G+u)*G+v

def term (p N s A i t u v : PTm n) :=
  recode (cell A (transportIndex p N s (groupWord p N s u) (groupWord p N s v) i) t)

def fetch (p N s A G i j : PTm n) :=
  term p N s A i (quo (quo j G) G) (rem (quo j G) G) (rem j G)

def orbitBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  fetch (fstT (fstT x)) (sndT (fstT x)) (sndT x) (fstT y) (sndT y) (var 0) (var 1)

def orbit (p N s A m : PTm n) :=
  let G := survivors p N s
  table orbitBody G (width G m) (pairT (parameters p N s) (pairT A G))

ipra_subst width
ipra_subst pack
ipra_subst term
ipra_subst fetch [quo,rem,subst_ap2]
ipra_subst orbit

theorem orbit_shape (p N s A m : PTm n) :
    let G := survivors p N s
    Γ ⊢[PRAAx] shape (orbit p N s A m) G (width G m) :=
  LeanProofs.IPRA.Foundations.Table.table_scalar_shape _ _ _ _

theorem orbit_at (p N s A m i j : PTm n) :
    let G := survivors p N s
    (Γ ⊢[PRAAx] lt i G) → (Γ ⊢[PRAAx] lt j (width G m)) →
    (Γ ⊢[PRAAx] cell (orbit p N s A m) i j ≐ fetch p N s A G i j) := by
  intro G hi hj
  refine (table_lookup orbitBody _ _ _ _ _ hi hj).eqTrans ?_
  unfold parameters
  ipra_eval [orbitBody,subst_fetch]

theorem pack_lt {G m t u v : PTm n} (ht : Γ ⊢[PRAAx] lt t m)
    (hu : Γ ⊢[PRAAx] lt u G) (hv : Γ ⊢[PRAAx] lt v G) :
    Γ ⊢[PRAAx] lt (pack G t u v) (width G m) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul ht hu) hv

theorem packed (p N s A m i t u v : PTm n) :
    let G := survivors p N s
    (Γ ⊢[PRAAx] lt i G) → (Γ ⊢[PRAAx] lt t m) →
    (Γ ⊢[PRAAx] lt u G) → (Γ ⊢[PRAAx] lt v G) →
    (Γ ⊢[PRAAx] cell (orbit p N s A m) i (pack G t u v) ≐ term p N s A i t u v) := by
  intro G hi ht hu hv
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have a := BlockSum.qr_block (i := t*G+u) pos hv
  have b := BlockSum.qr_block (i := t) pos hu
  refine (orbit_at p N s A m i _ hi (pack_lt ht hu hv)).eqTrans ?_
  unfold fetch pack
  ipra_rw [a.andE₁,a.andE₂,b.andE₁,b.andE₂] using [subst_term]

#print axioms orbit_shape
#print axioms orbit_at
#print axioms packed

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
