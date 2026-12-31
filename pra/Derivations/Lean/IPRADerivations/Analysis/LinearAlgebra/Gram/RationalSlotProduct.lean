import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyKronSlot
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCopies
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularImage

/-! # Restricting a split projector to one residue component

If B kills its adjoint modulo p, the same holds for DB. Regularity
makes D commute with B, so their product is still idempotent modulo p.
The conjugate factor kills every selected row independently of D. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (regular_comm)
open RationalBlockTriangular (zeroMat matAdd_congr_matEq)
open RationalCyclicAction (copies power_copies power_of_matEq difference_copies integral_copies)
open RationalDivision (rationalEq_refl)
open RationalImageProjector (adjoint_congr adjoint_regular adjoint_product)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalKroneckerProduct (matKron_id matKron_scale_left matKron_add_left
  matKron_congr_matEq matMul_matKron)
open RationalLocalModuleLength (peDivRect peDivRect_matMul_right peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (metricAdjoint metricAdjoint_mul matSub_zero_right)
open RationalMatrixValuation (modAt eqAt symmAt transAt leftAt rightAt congrAt kronRightAt
  of_equal bound_of_divisible actsLeft fixesRows rowSelector rowSelector_regular rowSelector_integer)
open RationalMetricTraceInequalities (rectMetricAdjoint_eq_of_pair adjoint_pair_flip)
open RationalNormRows (conjugatePair conjugate_adjoint)
open RationalResidueProjector (projects complement orthogonal complement_regular complement_integer)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram inRegAlg inRegAlg_mul inRegAlg_congr_matEq
  isRatAlg algCoords regRep_algStar)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p E a C h A B D m k L r t : PTm n}

theorem projector_square_at (hp : Γ ⊢[PRAAx] prime p) (pr : Γ ⊢[PRAAx] projects p A h) :
    Γ ⊢[PRAAx] modAt p one (matMul A A h h h) A h h := by
  unfold projects orthogonal complement at pr
  refine symmAt hp (of_equal hp ?_ (bound_of_divisible hp pr))
  ipra_mat_expr

theorem complement_square_at (hp : Γ ⊢[PRAAx] prime p) (pr : Γ ⊢[PRAAx] projects p A h) :
    let U := complement A h
    Γ ⊢[PRAAx] modAt p one (matMul U U h h h) U h h := by
  dsimp only [complement]
  refine of_equal hp ?_ (projector_square_at hp pr)
  ipra_mat_expr

theorem regular_adjoint_integral (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (rd : Γ ⊢[PRAAx] inRegAlg E a h D) (idp : Γ ⊢[PRAAx] integralRect p D h h) :
    Γ ⊢[PRAAx] integralRect p (metricAdjoint (basisTraceGram E C h) D h) h h := by
  let T := basisTraceGram E C h
  have star := b.andE₂.andE₁
  have d := b.andE₂.andE₂.andE₂.andE₂.andE₂
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have ic := integral_of_integer hp b.andE₂.andE₂.andE₂.andE₁
  have e : Γ ⊢[PRAAx] matEq (metricAdjoint T D h) (matMul C (matMul D C h h h) h h h) h h :=
    ipra_chain matEq_trans [adjoint_congr T rd,adjoint_regular (algCoords D a h) star nz,
      regRep_algStar E a C h _ star,
      matEq_symm (matMul_congr_right C h h h (matMul_congr_left C h h h rd))]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) e
    (integralRect_matMul _ _ _ _ _ _ hp ic (integralRect_matMul _ _ _ _ _ _ hp idp ic))

theorem conjugate_right_adjoint (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B) :
    Γ ⊢[PRAAx] matEq (metricAdjoint (basisTraceGram E C h) B h) A h h := by
  have d := b.andE₂.andE₂.andE₂.andE₂.andE₂
  exact rectMetricAdjoint_eq_of_pair (symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁)
    (adjoint_pair_flip d.andE₁ d.andE₁ (matEq_symm (conjugate_adjoint b.andE₂.andE₁ cg)))

/-- In the factor order of `RationalNormRows.projector_pair`, B selects the
rows killed by the original generator. -/
theorem slot_of_conjugates (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (ib : Γ ⊢[PRAAx] integerRect B h h) (pb : Γ ⊢[PRAAx] projects p B h)
    (ba : Γ ⊢[PRAAx] orthogonal p B A h) :
    Γ ⊢[PRAAx] slotProjector p E a C B h := by
  refine ipra_and [cg.andE₂.andE₁,integral_of_integer hp ib,projector_square_at hp pb,?_]
  exact of_equal hp (matEq_trans (matSub_zero_right _ _ _)
    (matMul_congr_right B h h h (conjugate_right_adjoint b cg))) (bound_of_divisible hp ba)

theorem commuting_square_at (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A h h) (ib : Γ ⊢[PRAAx] integralRect p B h h)
    (comm : Γ ⊢[PRAAx] matEq (matMul B A h h h) (matMul A B h h h) h h)
    (aa : Γ ⊢[PRAAx] modAt p k (matMul A A h h h) A h h)
    (bb : Γ ⊢[PRAAx] modAt p k (matMul B B h h h) B h h) :
    let S := matMul A B h h h
    Γ ⊢[PRAAx] modAt p k (matMul S S h h h) S h h := by
  intro S
  have q := transAt hp (rightAt hp aa (integralRect_matMul _ _ _ _ _ _ hp ib ib))
    (leftAt hp ia bb)
  refine transAt hp (eqAt hp ?_) q
  unfold S
  ipra_mat_mul [comm]

theorem slot_product (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (rd : Γ ⊢[PRAAx] inRegAlg E a h D) (idp : Γ ⊢[PRAAx] integralRect p D h h)
    (dd : Γ ⊢[PRAAx] modAt p one (matMul D D h h h) D h h)
    (sb : Γ ⊢[PRAAx] slotProjector p E a C B h) :
    Γ ⊢[PRAAx] slotProjector p E a C (matMul D B h h h) h := by
  have alg := b.andE₂.andE₁.andE₁
  have d := b.andE₂.andE₂.andE₂.andE₂.andE₂
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have adj := regular_adjoint_integral hp b rd idp
  unfold slotProjector at sb
  ipra_rcases sb as ⟨rb,ib,bb,orth⟩
  refine ipra_and [inRegAlg_mul alg.andE₁ rd rb,integralRect_matMul _ _ _ _ _ _ hp idp ib,
    commuting_square_at hp idp ib (regular_comm alg rb rd) dd bb,?_]
  refine congrAt hp (rightAt hp (leftAt hp idp orth) adj) ?_ ?_
  · ipra_mat_mul [metricAdjoint_mul (basisTraceGram E C h) D B h nz]
  · ipra_mat_expr

/-- Only the operator D needs to be evaluated. The opposite operator
vanishes without knowing how conjugation permutes the residue labels. -/
theorem slot_product_rows (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (rd : Γ ⊢[PRAAx] inRegAlg E a h D) (idp : Γ ⊢[PRAAx] integralRect p D h h)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (lb : Γ ⊢[PRAAx] fixesRows p one L r B h)
    (la : Γ ⊢[PRAAx] peDivRect p one (matMul L A r h h) r h)
    (act : Γ ⊢[PRAAx] actsLeft p one D L h r t) :
    let S := matMul D B h h h
    Γ ⊢[PRAAx] actsLeft p one S L h r t ⋏
      peDivRect p one (matMul L (metricAdjoint (basisTraceGram E C h) S h) r h h) r h := by
  intro S
  have d := b.andE₂.andE₂.andE₂.andE₂.andE₂
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  refine .andI (transAt hp (eqAt hp ?_) (transAt hp (rightAt hp lb idp) act)) ?_
  · exact matEq_trans (matMul_congr_right L r h h (regular_comm b.andE₂.andE₁.andE₁ rd cg.andE₂.andE₁))
      (matEq_symm (matMul_assoc L B D r h h h))
  · let J := metricAdjoint (basisTraceGram E C h) D h
    have e := adjoint_product (M := D) nz (matEq_refl J h h) (conjugate_right_adjoint b cg)
    exact peDivRect_congr_matEq hp (matEq_trans (matMul_congr_right L r h h e)
      (matEq_symm (matMul_assoc L A J r h h h)))
      (peDivRect_matMul_right hp la (regular_adjoint_integral hp b rd idp))

/-- Repeating a shifted-power selector on a final tensor factor is
equivalent to applying the selector to the repeated generator. -/
theorem selector_copies (p T m r v : PTm n) :
    Γ ⊢[PRAAx] matEq (rowSelector p (copies T m r) (m*r) v)
      (copies (rowSelector p T m v) m r) (m*r) (m*r) := by
  let z := natCode (pred p * v)
  have scalar := matEq_trans (matKron_scale_left (Γ := Γ) z (identityMat m) (identityMat r) m m r r)
    (scaleMat_congr_matEq (rationalEq_refl z) (matKron_id m r))
  have base := matEq_trans (matKron_add_left T (scaleMat z (identityMat m) m m) (identityMat r) m m r r)
    (matAdd_congr_matEq (matEq_refl _ _ _) scalar)
  exact matEq_trans (power_of_matEq (pred p) (matEq_symm base)) (power_copies _ m r (pred p))

theorem square_copies (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] modAt p k (matMul A A m m m) A m m) :
    let D := copies A m r
    Γ ⊢[PRAAx] modAt p k (matMul D D (m*r) (m*r) (m*r)) D (m*r) (m*r) := by
  refine transAt hp (eqAt hp ?_) (kronRightAt hp sq (integralRect_identityMat p r hp))
  exact matEq_trans (matMul_matKron A (identityMat r) A (identityMat r) m m m r r r)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))

theorem selected_copies {T v : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isRatAlg E a (m*r))
    (rt : Γ ⊢[PRAAx] inRegAlg E a (m*r) (copies T m r))
    (it : Γ ⊢[PRAAx] integerRect T m m) (pr : Γ ⊢[PRAAx] projects p (rowSelector p T m v) m) :
    let D := copies (complement (rowSelector p T m v) m) m r
    Γ ⊢[PRAAx] inRegAlg E a (m*r) D ⋏ integralRect p D (m*r) (m*r) ⋏
      modAt p one (matMul D D (m*r) (m*r) (m*r)) D (m*r) (m*r) := by
  intro D
  have reg := rowSelector_regular p v alg rt
  have rr := inRegAlg_congr_matEq (selector_copies p T m r v) reg
  exact ipra_and [
    inRegAlg_congr_matEq (difference_copies _ m r) (complement_regular alg rr),
    integral_copies r hp (integral_of_integer hp (complement_integer (rowSelector_integer p v it))),
    square_copies r hp (complement_square_at hp pr)]

#print axioms projector_square_at
#print axioms complement_square_at
#print axioms regular_adjoint_integral
#print axioms conjugate_right_adjoint
#print axioms slot_of_conjugates
#print axioms commuting_square_at
#print axioms slot_product
#print axioms slot_product_rows
#print axioms selector_copies
#print axioms square_copies
#print axioms selected_copies

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
