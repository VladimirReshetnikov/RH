import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupedProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiOperator

/-! # Jacobi representatives on increasing fillings

Each diagram column uses the Jacobi program in its own dimension.
The resulting filling matrix has exactly the original row Gram matrix,
while the input column Grams are nearly diagonal. Repeated occurrences
of the same input in the same dimension give the same representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingOccupancy (assigned subst_assigned assigned_at)
open GaussianJacobi (representative subst_representative representative_gram representative_row_gram_code)
open GaussianMatrixEnergy (squaredGain squaredGain_of_row_gram)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (qnormSq subst_qnormSq squaredTolerance)
open RationalGaussianEmbedding (scalarZero)
open RationalArgmin (rationalLE subst_rationalLE)
open SpreadMatrixCompression (rowGram subst_rowGram)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A E W d M Q R y k i j : PTm n} {g : PTm 2}

private def representativeBody : PTm 2 :=
  let D := fstT (var 1)
  let A := fstT (sndT (var 1))
  let Q := sndT (sndT (var 1))
  let m := dimension (entry D (var 0))
  representative (entry A (var 0)) m m Q

def representatives (D A d Q : PTm n) :=
  sequence representativeBody d (pairT D (pairT A Q))

ipra_subst representatives

theorem representatives_at (D A Q : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] entry (representatives D A d Q) k ≐ representative (entry A k) m m Q := by
  dsimp only
  ipra_seq hk [representativeBody,subst_representative,subst_entry,subst_dimension]

theorem representatives_row_gram (D A d : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] sameRowGrams D (representatives D A d Q) A d := by
  unfold sameRowGrams
  ipra_enter [hk] with [hq] using [subst_representatives]
  ipra_scope k sh Δ shifting [D,A,Q]
  ipra_rw [representatives_at D' A' Q' hk] using [subst_rowGram]
  exact representative_row_gram_code _ _ _ hq

theorem operator_representatives_row_gram (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hq : Γ ⊢[PRAAx] le one Q) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] rowGram (operator D (representatives D A d Q) d) b b ≐ rowGram (operator D A d) b b :=
  operator_row_gram_of_inputs hd (representatives_row_gram _ _ _ hq)

theorem squaredGain_representatives (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : let b := retainedFillingCount D d
         Γ ⊢[PRAAx] squaredGain (operator D A d) b b R) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D (representatives D A d Q) d) b b R :=
  squaredGain_of_row_gram hr (operator_representatives_row_gram A hd hq) h

theorem squaredGain_of_representatives (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : let b := retainedFillingCount D d
         Γ ⊢[PRAAx] squaredGain (operator D (representatives D A d Q) d) b b R) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) b b R :=
  squaredGain_of_row_gram hr (operator_representatives_row_gram A hd hq).eqSymm h

theorem representatives_off_diagonal (A : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let G := entry (grams D (representatives D A d Q) d) k
    Γ ⊢[PRAAx] rationalLE (qnormSq (cell G i j)) (RationalJacobi.twice (squaredTolerance one Q)) := by
  dsimp only
  ipra_rw [grams_at D (representatives D A d Q) hk,representatives_at D A Q hk]
    using [subst_rationalLE,subst_qnormSq,subst_cell,subst_gram]
  exact representative_gram _ _ hq hi hj hne

/-- Each column has the same dimension as its group. The heights may vary. -/
def assignedDimensions (g : PTm 2) (D E d y : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶
    dimension (entry (Syn.shift D) (var 0)) ≐
      dimension (entry (Syn.shift E) (inst2 g (var 0) (Syn.shift y))))

ipra_subst assignedDimensions

theorem assigned_dimension_at (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry D k) ≐ dimension (entry E (inst2 g k y)) := by
  ipra_elim h at k with [hk] using [assignedDimensions,subst_dimension,subst_entry,subst_inst2]

theorem assigned_representatives (Q : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y A W)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] assigned g d M y (representatives D A d Q) (representatives E W M Q) := by
  unfold assigned
  ipra_enter [hk] with [a,h] using [subst_assigned,subst_assignedDimensions,subst_representatives]
  ipra_scope k sh Δ shifting [D,E,A,W,Q]
  have v := assigned_at a hk
  refine .andI v.andE₁ ?_
  ipra_rw [representatives_at D' A' Q' hk,representatives_at E' W' Q' v.andE₁,
    v.andE₂,assigned_dimension_at h hk] using [subst_representative]

#print axioms subst_representatives
#print axioms representatives_at
#print axioms representatives_row_gram
#print axioms operator_representatives_row_gram
#print axioms squaredGain_representatives
#print axioms squaredGain_of_representatives
#print axioms representatives_off_diagonal
#print axioms subst_assignedDimensions
#print axioms assigned_dimension_at
#print axioms assigned_representatives

end LeanProofs.IPRA.Analysis.GaussianFillingAction
