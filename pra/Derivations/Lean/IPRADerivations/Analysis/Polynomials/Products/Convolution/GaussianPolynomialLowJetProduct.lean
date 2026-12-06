import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Low coefficient products with different stored degrees

Two actual buffers may have different numerical degrees while agreeing
at every low exponent. Original finite Cauchy sums then show that their
actual products agree at every low exponent too. Every original degree
guard is retained; both input buffers may otherwise be arbitrary raw
codes. The finite bounded syntax for this comparison is exposed for
later genuine object-theory induction on powers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialLowJetProduct

open_ipra
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialProduct (product)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside cauchySum termBody data term_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetEqual (P N Q M H : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift H)) ⟶
    exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0) ≐
      exponentCoefficient (Syn.shift Q) (Syn.shift M) (var 0))
ipra_subst jetEqual [Syn.subst_shift, Syn.shift_subst]
def jetSyntax (P N Q M H : PTm n) : BFm n := .all (succ H) (.eq
  (exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0))
    (exponentCoefficient (Syn.shift Q) (Syn.shift M) (var 0)))
theorem jet_formula (P N Q M H : PTm n) : formula (jetSyntax P N Q M H) = jetEqual P N Q M H := by
  simp [jetSyntax,jetEqual,formula]

theorem jet_at (P N Q M H e : PTm n) (h : Γ ⊢[PRAAx] jetEqual P N Q M H)
    (he : Γ ⊢[PRAAx] le e H) : Γ ⊢[PRAAx]
    exponentCoefficient P N e ≐ exponentCoefficient Q M e := by
  ipra_elim h at e with [Order.lt_succ_of_le he] using [jetEqual]

theorem product_reader (P N Q M P' N' Q' M' H e : PTm n)
    (hP : Γ ⊢[PRAAx] jetEqual P N P' N' H) (hQ : Γ ⊢[PRAAx] jetEqual Q M Q' M' H)
    (he : Γ ⊢[PRAAx] le e H) (hN : Γ ⊢[PRAAx] le e N) (hM : Γ ⊢[PRAAx] le e M)
    (hN' : Γ ⊢[PRAAx] le e N') (hM' : Γ ⊢[PRAAx] le e M') : Γ ⊢[PRAAx]
    exponentCoefficient (product P Q N M) (N+M) e ≐ exponentCoefficient (product P' Q' N' M') (N'+M') e := by
  refine (GaussianRationalLowCoefficientConvolution.product_exponent P Q N M e hN hM).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded termBody termBody (succ e) (data P Q N M e) (data P' Q' N' M' e) ?_).eqTrans
      (GaussianRationalLowCoefficientConvolution.product_exponent P' Q' N' M' e hN' hM').eqSymm)
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [hi0] with [hP, hQ, he, hN, hM, hN', hM']
  have hi := Order.le_of_lt_succ hi0
  have left := (exponent_inside _ _ _ (le_trans hi hN)).eqSymm.eqTrans
    ((jet_at _ _ _ _ _ _ hP (le_trans hi he)).eqTrans (exponent_inside _ _ _ (le_trans hi hN')))
  have right := (exponent_inside _ _ _ (le_trans (GaussianRationalMonicReconstruction.monus_le_left _ (var 0)) hM)).eqSymm.eqTrans
    ((jet_at _ _ _ _ _ _ hQ (le_trans (GaussianRationalMonicReconstruction.monus_le_left _ (var 0)) he)).eqTrans
      (exponent_inside _ _ _ (le_trans (GaussianRationalMonicReconstruction.monus_le_left _ (var 0)) hM')))
  exact (term_at _ _ _ _ _ (var 0)).eqTrans ((qmul_congr left right).eqTrans (term_at _ _ _ _ _ (var 0)).eqSymm)

theorem product_jet (P N Q M P' N' Q' M' H : PTm n)
    (hP : Γ ⊢[PRAAx] jetEqual P N P' N' H) (hQ : Γ ⊢[PRAAx] jetEqual Q M Q' M' H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (hN' : Γ ⊢[PRAAx] le H N') (hM' : Γ ⊢[PRAAx] le H M') : Γ ⊢[PRAAx]
    jetEqual (product P Q N M) (N+M) (product P' Q' N' M') (N'+M') H := by
  unfold jetEqual
  ipra_enter [he0] with [hP, hQ, hN, hM, hN', hM']
  have he := Order.le_of_lt_succ he0
  exact product_reader _ _ _ _ _ _ _ _ _ (var 0) hP hQ he
    (le_trans he hN) (le_trans he hM) (le_trans he hN') (le_trans he hM')

theorem actual_product_low_jet_different_degrees_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (jetEqual (var 0) (var 1) (var 4) (var 5) (var 8) ⟶ jetEqual (var 2) (var 3) (var 6) (var 7) (var 8) ⟶
      le (var 8) (var 1) ⟶ le (var 8) (var 3) ⟶ le (var 8) (var 5) ⟶ le (var 8) (var 7) ⟶
      jetEqual (product (var 0) (var 2) (var 1) (var 3)) (var 1+var 3)
        (product (var 4) (var 6) (var 5) (var 7)) (var 5+var 7) (var 8)) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (.impI (.impI
    (product_jet _ _ _ _ _ _ _ _ _ Prf.hyp0.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk
      Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0)))))))

end LeanProofs.IPRA.Analysis.GaussianPolynomialLowJetProduct
