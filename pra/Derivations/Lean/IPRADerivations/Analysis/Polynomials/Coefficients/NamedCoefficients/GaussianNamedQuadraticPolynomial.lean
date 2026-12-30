import IPRADerivations.Analysis.Polynomials.Horner.GaussianSignedQuadraticPolynomial
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName
import IPRADerivations.Analysis.Polynomials.Evaluation.NamedValues.GaussianGeneralPolynomialSamples
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.LogicTactics

/-! # Sampling signed quadratic coefficients at a common precision

An upper bound on the second row of signed integers gives one sampling
clock for the generator, independent of the power index. The sampled
polynomial is exactly the sum of the two signed Horner polynomials
after scaling the second by that generator sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedQuadraticPolynomial

open_ipra

open LeanProofs.IPRA.Foundations.BoundedSyntaxBackwardInduction (reverse_le reverse_complement)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_ext)
open GaussianBoundedConstantProductName (clock subst_clock name_regular sample_at)
open GaussianCoefficientNameBounds (unit_positive regularCoefficient CN)
open GaussianEuclideanDistanceName (pointCN point_cn_at)
open GaussianGeneralCoefficientNames (generalCN)
open GaussianGeneralPolynomialSamples (sample subst_sample sample_lookup)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul positive_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianSignedPoint (signedPoint subst_signedPoint signed_point_bounded)
open GaussianSignedQuadraticPolynomial (polynomial subst_polynomial coefficient_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (R x A B C D : PTm n) :=
  pairT (pairT R x) (pairT (pairT A B) (pairT C D))

def term (f : PR 2) (i k R x A B C D : PTm n) :=
  qadd (signedPoint (entry A i) (entry B i))
    (qmul (ap2 f (clock k R) x) (signedPoint (entry C i) (entry D i)))

def body (f : PR 2) (i k y : PTm n) :=
  let a := fstT (sndT y)
  let b := sndT (sndT y)
  term f i k (fstT (fstT y)) (sndT (fstT y)) (fstT a) (sndT a) (fstT b) (sndT b)

def coefficients (f : PR 2) : PR 3 := PTm.toPR (body f (var 0) (var 1) (var 2) : PTm 3)

def caps (m R C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le (Common.ad (entry (Syn.shift C) (var 0)) (entry (Syn.shift D) (var 0))) (Syn.shift R))

ipra_subst data
ipra_subst term [subst_qadd,subst_qmul,subst_signedPoint,subst_entry,subst_clock]
ipra_subst body [subst_term]
ipra_subst caps [Syn.shift_subst,Syn.subst_shift,Common.ad,subst_entry]

theorem read (f : PR 2) (i k R x A B C D : PTm n) :
    Γ ⊢[PRAAx] ap3 (coefficients f) i k (data R x A B C D) ≐ term f i k R x A B C D := by
  let y := data R x A B C D
  have start : Γ ⊢[PRAAx] ap3 (coefficients f) i k y ≐ body f i k y := by
    simpa [coefficients,ap3] using (toPR_eq (Γ := Γ) (body f (var 0) (var 1) (var 2) : PTm 3) ![i,k,y])
  refine start.eqTrans ?_
  ipra_eval [body,y,data,subst_term]

private theorem via_product (f : PR 2) (i k R x A B C D : PTm n) :
    Γ ⊢[PRAAx] ap3 (coefficients f) i k (data R x A B C D) ≐
      qadd (signedPoint (entry A i) (entry B i))
        (GaussianBoundedConstantProductName.sample f k R (signedPoint (entry C i) (entry D i)) x) :=
  (read f i k R x A B C D).eqTrans
    (qadd_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans (sample_at f k R _ x).eqSymm))

theorem regular (f : PR 2) (N R x A B C D : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (h : Γ ⊢[PRAAx] caps (succ N) R C D) :
    Γ ⊢[PRAAx] generalCN (coefficients f) N (data R x A B C D) := by
  unfold generalCN CN
  ipra_enter [hi] with [hf] using [GaussianEuclideanDistanceName.subst_pointCN,subst_data,
    GaussianCoefficientNameBounds.subst_regularCoefficient]
  ipra_scope i sh Δ shifting [R,x,A,B,C,D]
  have b := signed_point_bounded (entry C' i) (entry D' i) R' (Prf.impE h.allOpen.wk hi)
  have prod := name_regular f R' _ x' (.andI hf b)
  unfold regularCoefficient
  ipra_enter with [prod] using [GaussianEuclideanDistanceName.subst_pointCN,
    GaussianBoundedConstantProductName.subst_data,subst_signedPoint,subst_entry,subst_data]
  ipra_scope [s,t] ne Ξ
  have den := positive_product (Γ := Ξ) _ _ (unit_positive s) (unit_positive t)
  exact distance_congr (via_product f (ne i) s (ne R') (ne x') (ne A') (ne B') (ne C') (ne D')).eqSymm
    (via_product f (ne i) t (ne R') (ne x') (ne A') (ne B') (ne C') (ne D')).eqSymm
    (zero_add _) (.eqRefl _) (sum_distance _ _ _ _ _ _ _ den
      (distance_refl_zero _ _ den) (point_cn_at _ _ s t prod))

/-- All sampled coefficients use the same observation of the generator. -/
theorem sample_eq (f : PR 2) (N s R x A B C D : PTm n) :
    Γ ⊢[PRAAx] sample (coefficients f) N s (data R x A B C D) ≐
      polynomial (ap2 f (clock s R) x) (succ N) A B C D := by
  refine sequence_ext _ _ (succ N) _ _ _ _ (.eqRefl _) (.eqRefl _) ?_
  ipra_enter [hi] using [subst_sample,subst_polynomial,subst_data,subst_clock,subst_entry]
  ipra_scope i sh Δ shifting [N,s,R,x,A,B,C,D]
  -- The ascending power index k corresponds to Horner slot i.
  let k := monus N' i
  have hj := Common.le_of_lt_succ hi
  have hk := Common.lt_succ_of_le (reverse_le _ _ hj)
  have back := reverse_complement N' i hj
  have right := coefficient_at (ap2 f (clock s' R') x') (succ N') A' B' C' D' k hk
  unfold GaussianBalancedRadiusSyntax.coefficient at right
  ipra_rw [pred_succ,back] at right using [subst_entry]
  exact (sample_lookup _ _ _ _ i hj).eqTrans
    ((read f k s' R' x' A' B' C' D').eqTrans right.eqSymm)

#print axioms read
#print axioms regular
#print axioms sample_eq

end LeanProofs.IPRA.Analysis.GaussianNamedQuadraticPolynomial
