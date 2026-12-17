import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily

/-! # Local integrality of a ratio of determinant weights

At each index the transport matrix `(C X) G⁻¹` has integral entries.
Its determinant is integral, even when neither determinant in the ratio
is integral separately. Multiplying the cleared identities first lets
us divide only once, by the nonzero weight of the family `G`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_product determinant_integral)
open RationalDivision (reciprocal multiply_reciprocal_right multiply_one_right
  multiply_rationalEq_congr rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans)
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matMul subst_matMul matMul_assoc matMul_congr_right matMul_id_right
  matEq_trans determinant_matMul determinant_congr_matEq integralRect subst_integralRect
  integralMatrix_of_integralRect integral_of_rationalEq)
open RationalNaturalProducts (multiply_shuffle)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant product
  subst_product product_zero product_succ)
open private body body_at from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily

variable {n : ℕ} {Γ : List (Fm PTm n)} {p C X G m N i : PTm n}

theorem weight_zero (X m : PTm n) : Γ ⊢[PRAAx] weight X m zero ≐ scalarOne :=
  product_zero _ _

theorem weight_succ (X m i : PTm n) :
    Γ ⊢[PRAAx] weight X m (succ i) ≐ multiply (weight X m i) (determinant (entry X i) m) :=
  (product_succ body i (pairT X m)).eqTrans (multiply_congr (.eqRefl _) (body_at X m i))

def transport (C X G m : PTm n) := matMul (matMul C X m m m) (leftInverse G m m) m m m

ipra_subst transport [subst_matMul,subst_leftInverse]

def transportInputs (p C X G m N : PTm n) :=
  let atIndex (Y : PTm n) := entry (Syn.shift Y) (var 0)
  let d := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integralRect (Syn.shift p) (transport (atIndex C) (atIndex X) (atIndex G) d) d d)

ipra_subst transportInputs [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_transport,subst_entry]

theorem transport_at (h : Γ ⊢[PRAAx] transportInputs p C X G m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integralRect p (transport (entry C i) (entry X i) (entry G i) m) m m := by
  ipra_elim h at i with [hi] using [transportInputs,subst_integralRect,subst_transport,subst_entry]

theorem transport_det (C X : PTm n) (hg : Γ ⊢[PRAAx] fullColumns G m m) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (transport C X G m) m) (determinant G m))
      (multiply (determinant C m) (determinant X m)) := by
  let A := matMul C X m m m
  have eq := matEq_trans (matMul_assoc A (leftInverse G m m) G m m m m)
    (matEq_trans (matMul_congr_right A m m m (left_inverse G m m hg)) (matMul_id_right A m m))
  exact rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _))
    (rationalEq_trans (determinant_congr_matEq _ _ _ eq) (determinant_matMul C X m))

private def transportBody : PTm 2 :=
  let j := var 0
  let a := fstT (var 1)
  let b := sndT (var 1)
  let d := sndT b
  determinant (transport (entry (fstT a) j) (entry (sndT a) j) (entry (fstT b) j) d) d

private theorem transport_body_at (C X G m i : PTm n) :
    Γ ⊢[PRAAx] inst2 transportBody i (pairT (pairT C X) (pairT G m)) ≐
      determinant (transport (entry C i) (entry X i) (entry G i) m) m := by
  ipra_eval [transportBody,subst_determinant,subst_transport,subst_entry]

def transportWeight (C X G m N : PTm n) :=
  product transportBody N (pairT (pairT C X) (pairT G m))

ipra_subst transportWeight [subst_product]

theorem transport_weight_succ (C X G m i : PTm n) :
    Γ ⊢[PRAAx] transportWeight C X G m (succ i) ≐ multiply (transportWeight C X G m i)
      (determinant (transport (entry C i) (entry X i) (entry G i) m) m) :=
  (product_succ transportBody i _).eqTrans
    (multiply_congr (.eqRefl _) (transport_body_at C X G m i))

theorem transport_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] transportInputs p C X G m N) :
    Γ ⊢[PRAAx] integral p (transportWeight C X G m N) := by
  refine integral_product transportBody p _ _ hp ?_
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_transportInputs,subst_integral,subst_inst2]
  ipra_scope j sh Δ shifting [C,X,G,m]
  ipra_rw [transport_body_at C' X' G' m' j] using [subst_integral]
  exact determinant_integral _ _ _ hp (integralMatrix_of_integralRect (transport_at h hi))

theorem transport_weight_eq (C X : PTm n) (hg : Γ ⊢[PRAAx] regular G m N) :
    Γ ⊢[PRAAx] multiply (transportWeight C X G m N) (weight G m N) ≐
      multiply (weight C m N) (weight X m N) := by
  ipra_induct_upto N using [subst_multiply,subst_weight,subst_transportWeight]
  · exact (multiply_congr (product_zero _ _) (weight_zero G m)).eqTrans
      (multiply_congr (weight_zero C m) (weight_zero X m)).eqSymm
  · ipra_step [ih,hi] with [hg] using
      [subst_regular,subst_multiply,subst_weight,subst_transportWeight]
    ipra_scope j sh Δ shifting [C,X,G,m]
    refine (multiply_congr (transport_weight_succ C' X' G' m' j) (weight_succ G' m' j)).eqTrans ?_
    refine Prf.eqTrans ?_ (multiply_congr (weight_succ C' m' j) (weight_succ X' m' j)).eqSymm
    exact (multiply_shuffle _ _ _ _).eqTrans
      ((multiply_rationalEq_congr (rationalEq_of_eq ih)
        (transport_det (entry C' j) (entry X' j) (regular_at hg hi))).eqTrans (multiply_shuffle _ _ _ _))

theorem weight_transport (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] regular G m N)
    (h : Γ ⊢[PRAAx] transportInputs p C X G m N) :
    Γ ⊢[PRAAx] integral p (multiply (multiply (weight C m N) (weight X m N))
      (reciprocal (weight G m N))) := by
  refine integral_of_rationalEq hp (multiply_guard _ _) ?_ (transport_integral hp h)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  refine (multiply_congr (transport_weight_eq C X hg).eqSymm (.eqRefl _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_reciprocal_right _ (weight_nonzero hg))).eqTrans
      (multiply_one_right _))

#print axioms transport_integral
#print axioms transport_weight_eq
#print axioms weight_transport

end LeanProofs.IPRA.Analysis.RationalDeterminantFamily
