import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameColumn

/-! Generate the two-sided ideal of a list of functions on
the split group. The column numbered (tG+u)G+v evaluates
the t-th seed at the product u i v of group elements. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)
open SpreadProjectorSize (onto subst_onto)
open SpreadPivotCoordinates (frame frame_shape frame_rank subst_frame)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)
open GaussianRationalHorner (canonical canonical_congr qmul)
open SpreadSingular (field subst_field belongs subst_belongs survivors subst_survivors
  groupWord subst_groupWord groupRank subst_groupRank product subst_product identity subst_identity
  reciprocal subst_reciprocal transportIndex subst_transportIndex transport_combine word_rank rank_word
  first_word word_belongs unit_belongs inverse_belongs product_belongs nonempty change_congr rank_congr
  left_identity right_identity right_inverse left_inverse)
open GaussianRationalFiberVandermonde (table_length table_row_length)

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
    Γ ⊢[PRAAx] shape (orbit p N s A m) G (width G m) := by
  intro G
  refine .andI (table_length _ _ _ _) ?_
  unfold G orbit
  ipra_enter [hi] using [subst_table,subst_parameters,subst_survivors,subst_width]
  exact table_row_length _ _ _ _ _ hi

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
