import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct
import IPRADerivations.Algebra.FiniteAlgebra.CyclicDualDilation
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity

/-! # A weighted sum of inverse dilations

The probe sums the vectors obtained by dilating T by the inverse of u,
with weight f(tu mod d, x). Testing X against it moves each unit dilation
to X. A zero weight removes its term without any condition on u. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicWeightedDilation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (inverseResidue subst_inverseResidue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_left)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open CyclicBinomial (coord coord_comm coord_congr)
open CyclicRing (times)
open private weighted_vector_summand_at weighted_product_coord_summand_at from
  IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u : PTm n}

def data (d T t x : PTm n) := pairT (pairT d T) (pairT t x)
ipra_subst data [subst_pairT]

def weight (f : PTm 2) : PTm 2 :=
  inst2 f (rem (fstT (sndT (var 1)) * var 0) (fstT (fstT (var 1)))) (sndT (sndT (var 1)))

def orbit : PTm 2 :=
  let p : PTm 2 := fstT (var 1)
  dilate (fstT p) (inverseResidue (var 0) (fstT p)) (sndT p)

theorem weight_at (f : PTm 2) (d T t x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (weight f) u (data d T t x) ≐ inst2 f (rem (t*u) d) x := by
  ipra_eval! [weight,data,subst_inst2,rem]

theorem orbit_at (d T t x u : PTm n) :
    Γ ⊢[PRAAx] inst2 orbit u (data d T t x) ≐ dilate d (inverseResidue u d) T := by
  ipra_eval [orbit,data,subst_dilate,subst_inverseResidue]

def component (f : PTm 2) := weightedVectorSummand (weight f) orbit

theorem component_at (d T : PTm n) (f : PTm 2) (t x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (component f) u (pairT d (data d T t x)) ≐
      rationalScale d (inst2 f (rem (t*u) d) x) (dilate d (inverseResidue u d) T) := by
  refine (weighted_vector_summand_at (weight f) orbit u d (data d T t x)).eqTrans ?_
  ipra_congr_app rationalScale [.eqRefl d,weight_at f d T t x u,orbit_at d T t x u]
    using [subst_rationalScale]

def probe (d T : PTm n) (f : PTm 2) (t x : PTm n) :=
  rationalVectorSum (component f) d d (pairT d (data d T t x))
ipra_subst probe [subst_rationalVectorSum,subst_pairT,subst_data]

def body (f : PTm 2) := weightedProductCoordSummand (weight f) orbit

def payload (d T t x X : PTm n) := productCoordData (cyclicTensor d) d X zero (data d T t x)
ipra_subst payload [subst_productCoordData,subst_cyclicTensor,subst_data]

theorem probe_coord (T : PTm n) (f : PTm 2) (t x X : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] coord d (probe d T f t x) X zero ≐ sum (body f) d (payload d T t x X) :=
  ipra_chain [coord_comm (probe d T f t x) X (c := zero) hd,
    ← rational_product_at (cyclicTensor d) d X (probe d T f t x) zero hd,
    rational_product_linear_comb_at (weight f) orbit (cyclicTensor d) d X d (data d T t x) zero hd]

theorem body_at (T : PTm n) (f : PTm 2) (t x X u : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 (body f) u (payload d T t x X) ≐
      multiply (inst2 f (rem (t*u) d) x)
        (entry (times d (dilate d (inverseResidue u d) T) X) zero) := by
  refine (weighted_product_coord_summand_at (weight f) orbit (cyclicTensor d) d X zero
    (data d T t x) u).eqTrans ?_
  refine multiply_congr (weight_at f d T t x u) ?_
  exact ipra_chain [coord_congr (d := d) (c := zero) (.eqRefl X) (orbit_at d T t x u),
    coord_comm X (dilate d (inverseResidue u d) T) (c := zero) hd,
    ← rational_product_at (cyclicTensor d) d (dilate d (inverseResidue u d) T) X zero hd]

theorem body_unit (T : PTm n) (f : PTm 2) (t x X : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] inst2 (body f) u (payload d T t x X) ≐
      multiply (inst2 f (rem (t*u) d) x) (entry (times d T (dilate d u X)) zero) :=
  (body_at T f t x X u (le_trans Common.one_le_two hd)).eqTrans
    (multiply_congr (.eqRefl _) (cyclic_dual_dilation T X hd hu).eqSymm)

theorem body_zero (T : PTm n) (f : PTm 2) (t x X : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hz : Γ ⊢[PRAAx] inst2 f (rem (t*u) d) x ≐ scalarZero) :
    Γ ⊢[PRAAx] inst2 (body f) u (payload d T t x X) ≐ scalarZero :=
  ipra_chain [body_at T f t x X u hd,multiply_congr hz (.eqRefl _),multiply_zero_left _]

#print axioms weight_at
#print axioms orbit_at
#print axioms component_at
#print axioms probe_coord
#print axioms body_at
#print axioms body_unit
#print axioms body_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicWeightedDilation
